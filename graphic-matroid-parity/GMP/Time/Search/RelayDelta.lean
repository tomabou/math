import GMP.Time.Search.RelayOrigin

/-!
# A scalar guard for all equal-time propagations
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

abbrev Setup := Sparse × ℕ × ℕ × ℕ
def request (m : Sparse) (b d x : ℕ) : Setup := (m,b,d,x)

def levelAt (z : Pair) :=
  Cost.bind (Cost.sub z.2 1) fun t =>
  Cost.div t z.1

def stamp (z : ℕ × Pair) :=
  Cost.bind (levelAt (z.1,z.2.1)) fun h =>
  Cost.bind (levelAt (z.1,z.2.2)) fun l =>
  Cost.add h l

def now (z : Setup × ℕ) :=
  Cost.bind (Sparse.probe (z.1.1,z.2)) fun y =>
  Cost.branch (Cost.eq y 0) (fun _ => ret false) (fun _ =>
    Cost.bind (stamp (z.1.2.1,z.1.2.2.2,y)) fun e =>
    Cost.eq e z.1.2.2.1)

def gate (m : Sparse) (b d x i : ℕ) :=
  decide (m.value i ≠ 0 ∧ day b x (m.value i) = d)

theorem gate_iff : gate m b d x i = true ↔ m.value i ≠ 0 ∧ day b x (m.value i) = d :=
  decide_eq_true_iff

theorem levelAt_expr : Expr Bit levelAt := by certify_cost
theorem stamp_expr : Expr Bit stamp := by certify_cost [levelAt_expr]
theorem now_expr : Expr Bit now := by certify_cost [Sparse.probe_checked (F:=Bit),stamp_expr]

theorem levelAt_eq (b x : ℕ) : levelAt (b,x) = (height b x,3) := rfl
theorem stamp_eq (b x y : ℕ) : stamp (b,x,y) = (day b x y,9) := rfl

theorem now_spec (m : Sparse) (b d x n : ℕ) : Bounded now (request m b d x) n 38 (gate m b d x) := by
  constructor <;> intro i _
  all_goals
    by_cases v : m.value i = 0 <;>
      simp [now,request,Cost.bind,Cost.branch,Cost.eq,ret,Sparse.probe_eq,stamp_eq,gate,v]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans decide_eq_true_iff.symm)

structure Seeds (D : System) (P m : Sparse) (b : ℕ) (τ : Stamp)
    (d x : ℕ) (a : Edges) : Prop where
  clock : τ < atTime d x
  pos : x ≠ 0
  high : d < 2*height b x
  sound : ∀ ⦃i j⦄, (i,j) ∈ a → Event D P m b i j ∧ Before P m b i j = atTime d x
  complete : ∀ ⦃i j⦄, Pending D P m b τ i j → Before P m b i j ≤ atTime d x → (i,j) ∈ a

abbrev Flow (D : System) (W : Web) (m : Sparse) (b d x : ℕ) (P : Sparse) (a : Edges)
    (P' : Sparse) (q : Edges) (z : Array ℕ) :=
  Wave D.count W.front (gate m b d x) x P a P' q z

theorem Seeds.label (s : Seeds D P m b τ d x a) (e : (i,j) ∈ a) :
    P.value i = x ∧ gate m b d x j = true := by
  obtain ⟨h,u⟩ := s.sound e
  obtain ⟨k,l⟩ := time_same.mp u
  exact ⟨l,gate_iff.mpr ⟨h.low,l ▸ k⟩⟩

theorem Seeds.fit (s : Seeds D P m b τ d x a) (w : D.Safe c) : Fits a D.count :=
  fun _ h => w.on_bound (w.ends (s.sound h).1.edge).2

theorem Stored_rows (s : Stored W D) (w : D.Safe c) : BoundedRows W.front D.count :=
  fun _ _ h => w.on_bound (w.ends ((s.forward _ _).mp h)).2

end GMP.Search.Relay

/-!
# Only the active high label moves along a due wave
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

theorem Seeds.arrived (s : Seeds D P m b τ d x a) (w : Stored W D)
    (v : D.Safe c) (h : High D S P m b τ) (p : Generated W.front (gate m b d x) a i) :
    D.on i ∧ Reached D S i x ∧ gate m b d x i = true := by
  induction p with
  | seed p t e =>
    have l := (s.sound t).1
    obtain rfl := (s.label t).1
    exact ⟨(v.ends l.edge).2,(h.legal l.high).2.next l.edge,e⟩
  | next _ u r ih =>
    have l := (w.forward _ _).mp u
    exact ⟨(v.ends l).2,ih.2.1.next l,r⟩

theorem Seeds.raise (s : Seeds D P m b τ d x a) (w : Stored W D) (v : D.Safe c)
    (h : High D S P m b τ) (f : Flow D W m b d x P a P' q z) :
    High D S P' m b (atTime d x) := by
  refine ⟨f.size,?_,?_,h.closed,?_⟩
  · intro i t
    rcases f.marks i with e | ⟨_,_,l,g⟩
    · rw [e] at t ⊢
      exact h.legal t
    obtain ⟨r,k,_⟩ := s.arrived w v h g
    rw [l]
    exact ⟨r,k⟩
  · intro i y u
    obtain ⟨r,t⟩ := h.start u
    exact ⟨(f.keep (i:=q.size) (j:=i) (by rwa [r])).trans r,t⟩
  intro i t
  rcases f.marks i with e | ⟨_,_,l,g⟩
  · unfold Before
    rw [e] at t ⊢
    exact (h.written t).imp_right (fun r => ⟨r.1,r.2.trans s.clock.le⟩)
  obtain ⟨u,k⟩ := gate_iff.mp (s.arrived w v h g).2.2
  exact .inr ⟨u,by rw [Before,l,due,k]⟩

theorem Seeds.edge (s : Seeds D P m b τ d x a) (w : Stored W D)
    (f : Flow D W m b d x P a P' q z) (o : (i,j) ∈ q) :
    D.link i j ∧ P'.value i = x := by
  rcases (f.tasks (i,j)).mp o with p | ⟨e,r⟩
  · have v := (s.sound p).1
    exact ⟨v.edge,(f.keep v.high).trans (s.label p).1⟩
  exact ⟨(w.forward _ _).mp r,(f.label e).2.1⟩

theorem Seeds.event (s : Seeds D P m b τ d x a) (w : Stored W D)
    (f : Flow D W m b d x P a P' q z) (o : (i,j) ∈ q) (h : gate m b d x j = true) :
    Event D P' m b i j ∧ Before P' m b i j = atTime d x := by
  obtain ⟨e,t⟩ := s.edge w f o
  obtain ⟨y,p⟩ := gate_iff.mp h
  refine ⟨⟨e,by rw [t]; exact s.pos,y,?_⟩,by rw [Before,t,due,p]⟩
  rw [t,HighSide]
  have z := s.high
  unfold day at p
  omega

end GMP.Search.Relay

/-!
# Events met in the wave are due or strictly later
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

def Output (m : Sparse) (b d x : ℕ) (q : Edges) (u v : ℕ) :=
  u = x ∧ ∃ i j, (i,j) ∈ q ∧ gate m b d x j = true ∧ v = m.value j

def Combine (J K : Links) : Links := fun u v => J u v ∨ K u v

theorem Seeds.moment (s : Seeds D P m b τ d x a) (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J) (f : Flow D W m b d x P a P' q z)
    (o : (i,j) ∈ q) (l : m.value j ≠ 0) :
    atTime d x ≤ Before P' m b i j := by
  rw [Before,(s.edge w f o).2]
  rcases (f.tasks (i,j)).mp o with u | ⟨g,r⟩
  · exact (show due b x (m.value j) = _ by rw [due,(gate_iff.mp (s.label u).2).2]).ge
  have t := (gate_iff.mp (s.arrived w v h.high (f.label g).2.2).2.2).2
  exact (show atTime d x = due b x (m.value i) by rw [due,t]).le.trans
    (due_right _ _ (h.low.order ((w.forward _ _).mp r) l).2)

theorem Seeds.outgoing (s : Seeds D P m b τ d x a) (w : Stored W D)
    (f : Flow D W m b d x P a P' q z) (o : (i,j) ∈ q)
    (u : Event D P' m b i j) (t : Before P' m b i j = atTime d x) :
    gate m b d x j = true := by
  rw [Before,(s.edge w f o).2] at t
  exact gate_iff.mpr ⟨u.low,(time_same.mp t).1⟩

theorem High.prior (h : High D S P m b τ) (e : Event D P m b i j)
    (g : P.value j ≠ 0) (u : τ ≤ Before P m b i j) :
    Earlier (P.value j) (P.value i) := by
  refine ⟨g,(due_left b (m.value j)).le_iff_le.mp ?_⟩
  rcases h.written g with p | p
  · exact False.elim (h.closed p e.edge)
  exact p.2.trans u

theorem Seeds.handled (s : Seeds D P m b τ d x a) (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J) (f : Flow D W m b d x P a P' q z)
    (o : (i,j) ∈ q) (u : Event D P' m b i j) (t : Before P' m b i j ≤ atTime d x) :
    Earlier (P'.value j) (P'.value i) ∧ Output m b d x q (P'.value i) (m.value j) := by
  have time := le_antisymm t (s.moment w v h f o u.low)
  have gate := s.outgoing w f o u time
  have hit : P'.value j ≠ 0 := f.hit o gate
  exact ⟨(s.raise w v h.high f).prior u hit time.ge,(s.edge w f o).2,i,j,o,gate,rfl⟩

theorem Seeds.finish (s : Seeds D P m b τ d x a) (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J) (f : Flow D W m b d x P a P' q z) :
    State D S T P' m b (atTime d x) (Combine J (Output m b d x q)) := by
  have k := s.raise w v h.high f
  refine ⟨h.low,k,⟨?_⟩,?_⟩
  · intro i j e t
    by_cases n : (i,j) ∈ q
    · exact (s.handled w v h f n e t).imp_right Or.inr
    have y := mt (f.tasks _).mpr n
    have g : P'.value i = P.value i :=
      (f.marks i).resolve_right (fun p => y (.inr ⟨p.1,(w.forward i j).mpr e.edge⟩))
    have x₁ : Event D P m b i j := ⟨e.edge,g ▸ e.high,e.low,g ▸ e.side⟩
    rw [Before,g] at t
    have pt : Before P m b i j ≤ τ :=
      le_of_not_gt (fun r => y (.inl (s.complete ⟨x₁,r⟩ t)))
    obtain ⟨r,j⟩ := h.history.done x₁ pt
    rw [g,f.keep r.1]
    exact ⟨r,.inl j⟩
  rintro i j (r|⟨rfl,a,b,o,g,rfl⟩)
  · exact h.reports r
  rw [← (s.edge w f o).2]
  exact (s.event w f o g).1.connects k h.low

end GMP.Search.Relay

/-!
# Exact update of the pending set across one high turn
-/

namespace GMP.Search.Relay

open GMP.Cost GMP.Queries.Digit Street Pouch Hub

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Stamp} {J : Links}

def Repeat (m : Sparse) (b d x : ℕ) (q : Edges) : Links :=
  fun i j => (i,j) ∈ q ∧ m.value j ≠ 0 ∧ HighSide b x (m.value j) ∧ d < day b x (m.value j)

theorem Event.updated (e : Event D P m b i j) (v : P'.value i = P.value i) :
    Event D P' m b i j :=
  ⟨e.edge,by rw [v]; exact e.high,e.low,by rw [v]; exact e.side⟩

theorem Seeds.balance (s : Seeds D P m b τ d x a) (w : Stored W D)
    (f : Flow D W m b d x P a P' q z) (i j : ℕ) :
    Pending D P' m b (atTime d x) i j ↔
      (Pending D P m b τ i j ∧ (i,j) ∉ a) ∨ Repeat m b d x q i j := by
  constructor
  · rintro ⟨e,r⟩
    by_cases p : (i,j) ∈ q
    · have eq := (s.edge w f p).2
      have side := e.side
      rw [Before,eq] at r
      rw [eq] at side
      exact .inr ⟨p,e.low,side,(atTime_lt.mp r).resolve_right (fun k => (lt_irrefl _ k.2))⟩
    have n := mt (f.tasks _).mpr p
    have t : P'.value i = P.value i :=
      (f.marks i).resolve_right (fun k => n (.inr ⟨k.1,(w.forward _ _).mpr e.edge⟩))
    rw [Before,t] at r
    exact .inl ⟨⟨e.updated t.symm,s.clock.trans r⟩,fun a => n (.inl a)⟩
  rintro (⟨⟨e,t⟩,n⟩|⟨p,h,k,r⟩)
  · have v := f.keep e.high
    refine ⟨e.updated v,?_⟩
    rw [Before,v]
    exact lt_of_not_ge (fun q => n (s.complete ⟨e,t⟩ q))
  obtain ⟨e,l⟩ := s.edge w f p
  exact ⟨⟨e,by rw [l]; exact s.pos,h,by rwa [l]⟩,by rw [Before,l]; exact atTime_lt.mpr (.inl r)⟩

theorem Seeds.run (s : Seeds D P m b τ d x a) (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J) :
    ∃ P' q z fee, Hub.run now (start (request m b d x) x W.front P a) =
        (work (request m b d x) x W.front P' q z,fee) ∧
      Flow D W m b d x P a P' q z ∧
      State D S T P' m b (atTime d x) (Combine J (Output m b d x q)) ∧
      fee ≤ 19+196*q.size := by
  obtain ⟨P',q,z,fee,result,f,cost⟩ :=
    run_spec (now_spec m b d x _) w.ready.1 (Stored_rows w v)
      (Nat.pos_of_ne_zero s.pos) h.high.size (s.fit v)
  exact ⟨_,_,_,_,result,f,s.finish w v h f,cost⟩

end GMP.Search.Relay

