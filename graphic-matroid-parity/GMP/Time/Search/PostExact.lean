import GMP.Time.Search.RelayWait

/-!
# Scalar issue records and their exact addressing
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

/-- Day, high key, tail address and head address. -/
abbrev Ticket := Pair × Pair
abbrev Mail := Array Ticket × Edges
abbrev Decoder := (Bool × Pair) × Sparse × Sparse

def decoder (f : Bool) (b d : ℕ) (P m : Sparse) : Decoder := ((f,b,d),P,m)

def Decoder.rev (z : Decoder) := z.1.1
def Decoder.base (z : Decoder) := z.1.2.1
def Decoder.cut (z : Decoder) := z.1.2.2
def Decoder.high (z : Decoder) := z.2.1
def Decoder.low (z : Decoder) := z.2.2

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

def turn (f : Bool) (p : Pair) := if f then p.swap else p

def ticket (P m : Sparse) (b : ℕ) (p : Pair) : Ticket :=
  ((day b (P.value p.1) (m.value p.2),P.value p.1),p)

def check (z : ℕ × Pair) :=
  Cost.branch (Cost.eq z.2.1 0) (fun _ => ret false) (fun _ =>
  Cost.branch (Cost.eq z.2.2 0) (fun _ => ret false) (fun _ =>
    Cost.bind (levelAt (z.1,z.2.1)) fun h =>
    Cost.bind (levelAt (z.1,z.2.2)) fun l =>
    Cost.lt l h))

def decode (z : Decoder × Pair) :=
  Cost.bind (Street.move (z.1.1.1,z.2)) fun p =>
  Cost.bind (Sparse.probe (z.1.2.1,p.1)) fun x =>
  Cost.bind (Sparse.probe (z.1.2.2,p.2)) fun y =>
  Cost.bind (check (z.1.1.2.1,x,y)) fun h =>
  Cost.bind (stamp (z.1.1.2.1,x,y)) fun d =>
  ret ((h,(d,x),p,y) : Bool × Pair × Pair × ℕ)

theorem check_expr : Expr Bit check := by certify_cost [levelAt_expr]
theorem decode_expr : Expr Bit decode := by
  certify_cost [Street.move_expr,Sparse.probe_checked (F:=Bit),check_expr,stamp_expr]

def enabled (b x y : ℕ) := decide (x ≠ 0 ∧ y ≠ 0 ∧ height b y < height b x)

theorem check_spec (b x y : ℕ) :
    (check (b,x,y)).1 = enabled b x y ∧ (check (b,x,y)).2 ≤ 13 := by
  by_cases q : x = 0
  · simp [check,Cost.branch,Cost.eq,q,ret,enabled]
  by_cases r : y = 0
  · simp [check,Cost.branch,Cost.eq,q,r,ret,enabled]
  simp only [check,Cost.branch,Cost.eq,q,r,decide_false,Bool.false_eq_true,ite_false,
    Cost.bind,levelAt_eq,Cost.lt]
  refine ⟨Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ?_),by decide⟩
  rw [enabled,decide_eq_true_iff]
  simp [q,r]

def value (w : Decoder) (p : Pair) :=
  let i := turn w.rev p
  let t := ticket w.high w.low w.base i
  let y := w.low.value i.2
  (enabled w.base t.1.2 y,t.1,i,y)

theorem decode_spec (w : Decoder) (p : Pair) :
    (decode (w,p)).1 = value w p ∧ (decode (w,p)).2 ≤ 76 := by
  rcases w with ⟨⟨f,b,d⟩,P,m⟩
  rcases p with ⟨i,j⟩
  have q : flip f i j = turn f (i,j) := by cases f <;> rfl
  have l := check_spec b (P.value (turn f (i,j)).1) (m.value (turn f (i,j)).2)
  simp only [decode,Cost.bind,move_eq,q,Sparse.probe_eq,l.1,stamp_eq,ret]
  exact ⟨rfl,by omega⟩

end GMP.Search.Post

/-!
# Dispatching a single event
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

abbrev Item := Bool × Pair × Pair × ℕ

def deliver (z : (ℕ × Item) × Mail) : Run Mail :=
  let h := z.1.2
  Cost.branch (ret h.1)
    (fun _ =>
      Cost.branch (Cost.eq h.2.1.1 z.1.1)
        (fun _ => Cost.frame Cost.appendCell (z.2.1,z.2.2,h.2.1.2,h.2.2.2))
        (fun _ =>
          Cost.bind (Cost.frame Cost.appendCell (z.2.2,z.2.1,h.2.1,h.2.2.1)) fun r =>
          ret (r.2,r.1)))
    (fun _ => ret z.2)

def step (z : Pair × Decoder × Mail) :=
  Cost.bind (decode (z.2.1,z.1)) fun h =>
  Cost.frame deliver (z.2.1,(z.2.1.1.2.2,h),z.2.2)

def route := Each.run step (0,0)

theorem append_checked : Checked Bit (Cost.appendCell (Y:=Ticket)) :=
  .appendCell (.scalar (.pair (.pair .index .index) (.pair .index .index)))

theorem deliver_checked : Checked Bit deliver := by
  certify_cost [append_checked,Street.push_checked]

theorem step_checked : Checked Bit step := by certify_cost [decode_expr,deliver_checked]

theorem route_checked : Checked Bit route := Each.checked (.pair .index .index) step_checked _

def update (d : ℕ) (h : Item) (U : Mail) : Mail :=
  if h.1 then if h.2.1.1 = d then
    (U.1,U.2.push (h.2.1.2,h.2.2.2))
  else (U.1.push (h.2.1,h.2.2.1),U.2)
  else U

theorem deliver_spec (d : ℕ) (h : Item) (U : Mail) :
    (deliver ((d,h),U)).1 = update d h U ∧ (deliver ((d,h),U)).2 ≤ 8 := by
  simp only [deliver,Cost.branch,Cost.bind,ret,Cost.eq,Cost.frame,Cost.appendCell,
    decide_eq_true_eq,update]
  split_ifs <;> exact ⟨rfl,by omega⟩

theorem step_spec (w : Decoder) (p : Pair) (U : Mail) :
    (step (p,w,U)).1 = (w,update w.cut (value w p) U) ∧ (step (p,w,U)).2 ≤ 85 := by
  obtain ⟨e,k⟩ := decode_spec w p
  obtain ⟨r,s⟩ := deliver_spec w.cut (value w p) U
  simp only [step,Cost.bind,e,Cost.frame,← show w.cut = w.1.2.2 from rfl,r]
  exact ⟨trivial,by omega⟩

def length (U : Mail) := U.1.size+U.2.size
def send (w : Decoder) (g : List Pair) (U : Mail) :=
  g.foldl (fun acc p => update w.cut (value w p) acc) U

theorem update_length (d : ℕ) (h : Item) (U : Mail) :
    length (update d h U) ≤ length U+1 := by
  unfold update
  split_ifs <;> simp only [length,Array.size_push] <;> omega

theorem send_spec (w : Decoder) (g : List Pair) (U : Mail) :
    (Each.applyAll step g (w,U)).1 = (w,send w g U) ∧
    (Each.applyAll step g (w,U)).2 ≤ 86*g.length ∧ length (send w g U) ≤ length U+g.length := by
  induction g generalizing U with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons p g ih =>
    obtain ⟨r,t⟩ := step_spec w p U
    obtain ⟨x,b,l⟩ := ih (update w.cut (value w p) U)
    have y := update_length w.cut (value w p) U
    simp only [Each.applyAll,Cost.bind,r,List.length_cons]
    exact ⟨x,by omega,l.trans (by omega)⟩

end GMP.Search.Post

/-!
# Membership invariants for every emitted or postponed event
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

def RawLater (d : ℕ) (h : Item) (u : Ticket) :=
  h.1 = true ∧ h.2.1.1 ≠ d ∧ u = (h.2.1,h.2.2.1)
def RawNow (d : ℕ) (h : Item) (p : Pair) :=
  h.1 = true ∧ h.2.1.1 = d ∧ p = (h.2.1.2,h.2.2.2)

theorem later (d : ℕ) (h : Item) (U : Mail) (u : Ticket) :
    u ∈ (update d h U).1 ↔ u ∈ U.1 ∨ RawLater d h u := by
  by_cases b : h.1 = true
  · by_cases w : h.2.1.1 = d <;> simp [update,RawLater,b,w]
  simp [update,RawLater,b]

theorem current (d : ℕ) (h : Item) (U : Mail) (p : Pair) :
    p ∈ (update d h U).2 ↔ p ∈ U.2 ∨ RawNow d h p := by
  by_cases b : h.1 = true
  · by_cases w : h.2.1.1 = d <;> simp [update,RawNow,b,w]
  simp [update,RawNow,b]

theorem mem_later (w : Decoder) (g : List Pair) (U : Mail) (u : Ticket) :
    u ∈ (send w g U).1 ↔ u ∈ U.1 ∨ ∃ p ∈ g, RawLater w.cut (value w p) u := by
  induction g generalizing U with
  | nil => simp [send]
  | cons p g ih =>
    change u ∈ (send _ _ (update w.cut (value w p) U)).1 ↔ _
    rw [ih,later]
    simp [List.mem_cons,or_assoc,or_and_right,exists_or]

theorem mem_now (w : Decoder) (g : List Pair) (U : Mail) (v : Pair) :
    v ∈ (send w g U).2 ↔ v ∈ U.2 ∨ ∃ p ∈ g, RawNow w.cut (value w p) v := by
  induction g generalizing U with
  | nil => simp [send]
  | cons p g ih =>
    change v ∈ (send _ _ (update w.cut (value w p) U)).2 ↔ _
    rw [ih,current]
    simp [List.mem_cons,or_assoc,or_and_right,exists_or]

def out (w : Decoder) (a : Edges) := send w a.toList (#[],#[])

def collect (t : Edges × Decoder) : Run (Decoder × Mail) :=
  Cost.bind (Cost.extend t 0 ((0,0),(0,0))) fun z =>
  Cost.bind (Cost.extend z 0 (0,0)) fun u =>
  Cost.bind (route (u.1.1.1,u.1.1.2,u.1.2,u.2)) fun p =>
  ret p.2

theorem collect_checked : Checked Bit collect := by certify_cost [route_checked]

theorem collect_spec (a : Edges) (w : Decoder) :
    (collect (a,w)).1 = (w,out w a) ∧ (collect (a,w)).2 ≤ 9+89*a.size ∧
      length (out w a) ≤ a.size := by
  obtain ⟨x,y,t⟩ := send_spec w a.toList (#[],#[])
  rw [Array.length_toList] at y t
  simp only [collect,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,route,Each.run_eq,
    x,ret,out]
  exact ⟨trivial,by omega,by simpa [length] using t⟩

end GMP.Search.Post

/-!
# Exact coverage of postponed tickets and same-day pairs
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

def Input (f : Bool) (q : Edges) (K : Links) :=
  ∀ i j, K i j ↔ turn f (i,j) ∈ q

def Letters (e : Edges) (J : Links) := ∀ i j, (i,j) ∈ e ↔ J i j

def Delayed (D : Array Ticket) (P m : Sparse) (b : ℕ) (K : Links) :=
  ∀ t, t ∈ D ↔ K t.2.1 t.2.2 ∧ t = ticket P m b t.2

theorem invol (f : Bool) (p : Pair) : turn f (turn f p) = p := by cases f <;> rfl

theorem later_iff :
    t₀ ∈ (out (decoder f b d P m) q).1 ↔
    turn f t₀.2 ∈ q ∧ Active P m b t₀.2.1 t₀.2.2 ∧
      day b (P.value t₀.2.1) (m.value t₀.2.2) ≠ d ∧ t₀ = ticket P m b t₀.2 := by
  rw [out,mem_later,or_iff_right (by simp)]
  constructor
  · rintro ⟨p,h,y,k,rfl⟩
    change enabled _ _ _ = true at y
    simp only [enabled,decide_eq_true_iff] at y
    change turn f (turn f p) ∈ q ∧ _
    rw [invol]
    exact ⟨by simpa using h,y,k,rfl⟩
  rintro ⟨t,p,g,e⟩
  refine ⟨_,by simpa using t,?_,?_,?_⟩
  · change enabled b (P.value (turn f (turn f t₀.2)).1) (m.value (turn f (turn f t₀.2)).2) = true
    rw [invol,enabled,decide_eq_true_iff]
    exact p
  · change day b (P.value (turn f (turn f t₀.2)).1) (m.value (turn f (turn f t₀.2)).2) ≠ d
    rwa [invol]
  change t₀ = ticket P m b (turn f (turn f t₀.2))
  rwa [invol]

theorem now_iff :
    v₀ ∈ (out (decoder f b d P m) q).2 ↔ ∃ i j,
    turn f (i,j) ∈ q ∧ Active P m b i j ∧ day b (P.value i) (m.value j) = d ∧
      v₀ = (P.value i,m.value j) := by
  rw [out,mem_now,or_iff_right (by simp)]
  constructor
  · rintro ⟨p,h,y,k,rfl⟩
    change enabled _ _ _ = true at y
    simp only [enabled,decide_eq_true_iff] at y
    refine ⟨(turn f p).1,(turn f p).2,?_,y,k,rfl⟩
    simpa [invol] using h
  rintro ⟨i,j,t,p,g,e⟩
  refine ⟨turn f (i,j),by simpa using t,?_⟩
  simp only [RawNow,value,decoder,Decoder.base,Decoder.rev,Decoder.high,Decoder.low,
    Decoder.cut,invol,ticket,enabled,decide_eq_true_iff]
  exact ⟨p,g,e⟩

end GMP.Search.Post

/-!
# Event batches by operation
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

theorem new_batch (u : Input f q K) :
    Delayed (out (decoder f b 0 P m) q).1 P m b (Added K P m b) := by
  intro t
  rw [later_iff,Added,u]
  constructor
  · rintro ⟨p,a,_,v⟩
    exact ⟨⟨p,a⟩,v⟩
  rintro ⟨⟨p,g⟩,v⟩
  exact ⟨p,g,(lt_of_le_of_lt (Nat.zero_le _) (ahead g.2.2)).ne',v⟩

theorem no_zero (b : ℕ) (P m : Sparse) (f : Bool) (q : Edges) :
    (out (decoder f b 0 P m) q).2 = #[] := by
  apply Array.ext'
  rw [Array.toList_empty]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v t
  obtain ⟨i,j,_,a,p,_⟩ := now_iff.mp (by simpa using t)
  exact (lt_of_le_of_lt (Nat.zero_le _) (ahead a.2.2)).ne' p

theorem forward (h : Lists q.toList K) : Input false q K := by
  intro i j
  simpa [turn] using (h i j).symm

theorem incoming (q : Edges) : Input true q (Incoming q) := fun _ _ => Iff.rfl

theorem wave_batch (s : Seeds D P m b τ d x a) (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J) (f : Flow D W m b d x P a P' q z) :
    Delayed (out (decoder false b d P' m) q).1 P' m b (Repeat m b d x q) := by
  rintro ⟨tag,i,j⟩
  rw [later_iff]
  constructor
  · rintro ⟨p,g,y,e⟩
    change (i,j) ∈ q at p
    have t := s.moment w v h f p g.2.1
    have k := (s.edge w f p).2
    have l : day b x (m.value j) ≠ d := k ▸ (show day b (P'.value i) (m.value j) ≠ d from y)
    rw [Before,k,due,atTime_le] at t
    exact ⟨⟨p,g.2.1,k ▸ (show HighSide b (P'.value i) (m.value j) from g.2.2),
      t.resolve_right (fun a => l a.1.symm)⟩,e⟩
  rintro ⟨⟨p,u,r,t⟩,e⟩
  have k := (s.edge w f p).2
  exact ⟨p,⟨k.symm ▸ s.pos,u,k.symm ▸ r⟩,k.symm ▸ t.ne',e⟩

theorem wave_now (s : Seeds D P m b τ d x a) (w : Stored W D)
    (f : Flow D W m b d x P a P' q z) :
    Letters (out (decoder false b d P' m) q).2 (Output m b d x q) := by
  intro u v
  rw [now_iff]
  constructor
  · rintro ⟨i,j,p,t,k,e⟩
    change (i,j) ∈ q at p
    have l := (s.edge w f p).2
    rw [l] at k e
    exact ⟨(Prod.mk.inj e).1,i,j,p,gate_iff.mpr ⟨t.2.1,k⟩,(Prod.mk.inj e).2⟩
  rintro ⟨rfl,i,j,p,t,rfl⟩
  have e := s.event w f p t
  exact ⟨i,j,p,e.1.active,(time_same.mp e.2).1,Prod.ext (s.edge w f p).2.symm rfl⟩

end GMP.Search.Post

