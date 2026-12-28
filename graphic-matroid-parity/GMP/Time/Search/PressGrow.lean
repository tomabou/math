import GMP.Time.Search.FolioTotal

/-!
# Translating local slots into chronological tickets
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

/-- A due ticket carries a graph index and two local slots. A high
ticket carries two raw scan keys and repeats the high key as destination. -/
abbrev Mail := Array Post.Ticket × Array Post.Ticket
abbrev State (X : Type) := Shelf X × ℕ × Mail

def letter (z : (Bool × Post.Ticket) × Mail) : Run Mail :=
  Cost.branch (ret z.1.1) (fun _ =>
    Cost.frame Cost.appendCell (z.2.1,z.2.2,z.1.2)) (fun _ =>
    Cost.bind (Cost.frame Cost.appendCell (z.2.2,z.2.1,z.1.2)) fun y =>
    ret (y.2,y.1))

def scan (z : Signal × ℕ × Node X) : Run (Bool × Post.Ticket) :=
  let w := z.1
  Cost.branch (ret w.1) (fun _ =>
    Cost.bind (Library.readSlot (z.2.2,w.2.2.1)) fun x =>
    Cost.bind (Library.readSlot (z.2.2,w.2.2.2)) fun y =>
    ret (true,(w.2.1,x.2.1),x.2.1,y.2.1)) (fun _ =>
    ret (false,(w.2.1,z.2.1),w.2.2))

def direct (z : Signal × State X) :=
  Cost.bind (scan (z.1,z.2.2.1,z.2.1.2)) fun w =>
  Cost.bind (Cost.frame letter ((z.2.1,z.2.2.1),w,z.2.2.2)) fun y =>
  ret (y.1.1,y.1.2,y.2)

def route (z : Events × State X) := Each.run direct Mini.Local.blank z

theorem letter_checked : Checked Bit letter := by certify_cost [Post.append_checked]

theorem scan_expr : Expr Bit (scan (X:=X)) := by
  unfold scan; certify_cost [Library.readSlot_expr (X:=X)]

theorem direct_checked : Checked Bit (direct (X:=X)) := by
  unfold direct; certify_cost [scan_expr (X:=X),letter_checked]

theorem route_checked : Checked Bit (route (X:=X)) :=
  Each.checked signal_scalar direct_checked _

def note (b : System) (g : ℕ) (u : Signal) : Post.Ticket :=
  let x := b.index u.2.2.1
  let y := b.index u.2.2.2
  if u.1 then ((u.2.1,x),x,y) else ((u.2.1,g),u.2.2)

def added (M : Mail) (v : Bool) (e : Post.Ticket) : Mail :=
  if v then (M.1,M.2.push e) else (M.1.push e,M.2)

def sent (b : System) (g : ℕ) (M : Mail) (l : List Signal) :=
  l.foldl (fun Y w => added Y w.1 (note b g w)) M

def length (M : Mail) := M.1.size+M.2.size

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}

theorem scan_spec (w : Held p q s) (z : ValidSignal q.b u) (g : ℕ) :
    (scan (u,g,s.2)).1 = (u.1,note q.b g u) ∧ (scan (u,g,s.2)).2 ≤ 5 := by
  obtain ⟨i,j⟩ := q.b.in_range z.2.2.1
  simp only [scan,Cost.branch,Cost.bind,w.valid.readSlot i,w.valid.readSlot j,ret,note,
    System.index]
  cases u.1 <;> exact ⟨rfl,of_decide_eq_true rfl⟩

theorem letter_spec (M : Mail) (v : Bool) (e : Post.Ticket) :
    (letter ((v,e),M)).1 = added M v e ∧ (letter ((v,e),M)).2 ≤ 6 := by
  cases v <;> exact ⟨rfl,of_decide_eq_true rfl⟩

theorem direct_spec (w : Held p q s) (z : ValidSignal q.b u) (g : ℕ) (M : Mail) :
    (direct (u,s,g,M)).1 = (s,g,added M u.1 (note q.b g u)) ∧
    (direct (u,s,g,M)).2 ≤ 13 := by
  obtain ⟨b,c⟩ := scan_spec w z g
  obtain ⟨a,d⟩ := letter_spec M u.1 (note q.b g u)
  simp only [direct,Cost.bind,b,Cost.frame,ret,a,true_and]
  omega

end GMP.Search.Press

/-!
# Exact size and support of translated events
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}

theorem size_add (M : Mail) (v : Bool) (e : Post.Ticket) :
    length (added M v e) = length M + 1 := by
  cases v <;> simp [length,added] <;> omega

theorem sent_length (b : System) (g : ℕ) (l : List Signal) (M : Mail) :
    length (sent b g M l) = length M + l.length := by
  induction l generalizing M with
  | nil => simp [sent]
  | cons x l ih =>
    change length (sent _ _ _ l) = _
    rw [ih,size_add,List.length_cons]
    omega

theorem range_eq (w : Held p q s) (all : ∀ u ∈ l, ValidSignal q.b u) (g : ℕ) (M : Mail) :
    (Each.applyAll direct l (s,g,M)).1 = (s,g,sent q.b g M l) ∧
      (Each.applyAll direct l (s,g,M)).2 ≤ 14*l.length := by
  induction l generalizing M with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x l ih =>
    have h : ∀ u ∈ l, ValidSignal q.b u :=
      fun u a => all u (List.mem_cons_of_mem _ a)
    obtain ⟨r,t⟩ := direct_spec w (all x List.mem_cons_self) g M
    obtain ⟨k,y⟩ := ih h (added M x.1 (note q.b g x))
    simp only [Each.applyAll,Cost.bind,r,List.length_cons,k]
    exact ⟨rfl,by omega⟩

theorem route_spec (w : Held p q s) (all : ∀ u ∈ A.toList, ValidSignal q.b u) (g : ℕ) (M : Mail) :
    ∃ n, route (A,s,g,M) = ((A,s,g,sent q.b g M A.toList),n) ∧ n ≤ 4+17*A.size := by
  obtain ⟨r,t⟩ := range_eq w all g M
  rw [Array.length_toList] at t
  unfold route
  rw [Each.run_eq,r]
  exact ⟨_,rfl,by omega⟩

def Out (v : Bool) (M : Mail) (e : Post.Ticket) := if v then e ∈ M.2 else e ∈ M.1

def In (g : ℕ) (b : System) (l : List Signal) (v : Bool) (e : Post.Ticket) :=
  ∃ y ∈ l, y.1 = v ∧ note b g y = e

theorem out_added (v w : Bool) (M : Mail) (a e : Post.Ticket) :
    Out v (added M w a) e ↔ Out v M e ∨ w = v ∧ a = e := by
  cases v <;> cases w <;> simp [Out,added,eq_comm]

theorem out_sent (v : Bool) (b : System) (g : ℕ) (M : Mail) (l : List Signal) (e : Post.Ticket) :
    Out v (sent b g M l) e ↔ Out v M e ∨ In g b l v e := by
  induction l generalizing M with
  | nil => simp [sent,In]
  | cons x l ih =>
    change Out v (sent b g (added M x.1 (note b g x)) l) e ↔ _
    rw [ih,out_added,or_assoc]
    exact or_congr Iff.rfl (by simp [In])

end GMP.Search.Press

/-!
# Locally issued tickets and the outgoing report relation
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}

def Due (M : Mail) (d g i j : ℕ) := ((d,g),i,j) ∈ M.1

def sentNow (d x y : ℕ) : Post.Ticket := ((d,x),x,y)

structure Delivers (g : ℕ) (b : System) (R I Y : Mini.Rel) (M M' : Mail) : Prop where
  preserve : ∀ e ∈ M.1, e ∈ M'.1
  prior : ∀ i j, R i j → I i j
  booked : ∀ i j, I i j → R i j ∨ Due M' (b.date i j) g i j
  sound : ∀ ⦃d h i j⦄, Due M' d h i j → Due M d h i j ∨ h = g ∧ I i j ∧ b.date i j = d
  appears : ∀ e, e ∈ M'.2 ↔ e ∈ M.2 ∨ ∃ x y, Y x y ∧ e = sentNow b.day x y
  legal : ∀ ⦃x y⦄, Y x y → ∃ i j, b.edges i j ∧ b.index i = x ∧ b.index j = y ∧ b.date i j = b.day

variable {R I Y : Mini.Rel} {d x y : ℕ}

theorem emitted (h : Cert.Batch b R I l) :
    Delivers g b R I (Cert.Line b l) M (sent b g M l) := by
  refine ⟨fun e t => (out_sent false b g M l e).mpr (.inl t),
    fun i j t => (h.booked i j).mpr (.inl t),?_,?_,?_,?_⟩
  · intro i j t
    exact ((h.booked i j).mp t).imp_right (fun u =>
      (out_sent false b g M l _).mpr (.inr ⟨_,u,rfl,rfl⟩))
  · intro d f i j t
    rcases (out_sent false b g M l ((d,f),i,j)).mp t with w|⟨⟨v,c,i',j'⟩,u,rfl,z⟩
    · exact .inl w
    change ((c,g),i',j') = ((d,f),i,j) at z
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := (show (c = d ∧ g = f) ∧ i' = i ∧ j' = j by simpa using z)
    have eq : b.date i' j' = c := (h.legal _ u).2.2.2.1
    exact .inr ⟨rfl,(h.booked _ _).mpr (.inr (by rw [eq]; exact u)),eq⟩
  · intro e
    refine (out_sent true b g M l e).trans (or_congr Iff.rfl ?_)
    constructor
    · rintro ⟨⟨v,c,i,j⟩,t,w,y⟩
      change v = true at w
      subst v
      have a : c = b.day := (h.legal _ t).2.2.2.2 rfl
      subst c
      exact ⟨_,_,⟨i,j,t,rfl,rfl⟩,y.symm⟩
    rintro ⟨x,y,⟨i,j,k,rfl,rfl⟩,rfl⟩
    exact ⟨_,k,rfl,rfl⟩
  rintro x y ⟨i,j,k,rfl,rfl⟩
  have t := h.legal _ k
  exact ⟨_,_,t.2.2.1,rfl,rfl,t.2.2.2.1⟩

theorem quiet_empty (a : ∀ u ∈ l, u.1 = false) :
    Cert.Line b l = (fun _ _ => False) := by
  funext i j
  apply propext
  exact ⟨by rintro ⟨_,_,z,_⟩; exact Bool.false_ne_true (a _ z).symm,False.elim⟩

theorem no_letters (h : Cert.Batch b R I l) (a : ∀ u ∈ l, u.1 = false) :
    Delivers g b R I (fun _ _ => False) M (sent b g M l) := by
  rw [← quiet_empty (b:=b) a]
  exact emitted h

end GMP.Search.Press

/-!
# Writing original edge numbers reached on a Grow scan
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}

abbrev IDs := Array ℕ

def output (z : ℕ × Shelf X × IDs) :=
  Cost.bind (Library.readSlot (z.2.1.2,z.1)) fun a =>
  Cost.frame Cost.appendCell (z.2.1,z.2.2,a.1)

def copy (z : IDs × Shelf X × IDs) := Each.run output 0 z

theorem append_ids : Checked Bit (Cost.appendCell (Y:=ℕ)) := .appendCell (.scalar .index)
theorem output_checked : Checked Bit (output (X:=X)) := by
  unfold output; certify_cost [Library.readSlot_expr (X:=X),append_ids]

theorem copy_checked : Checked Bit (copy (X:=X)) :=
  Each.checked .index output_checked _

def add (q : Card) (y : IDs) (l : List ℕ) :=
  (y.toList ++ l.map q.name).toArray

variable {L : List ℕ} {P : Pred} {y U : IDs}

theorem output_eq (w : Held p q s) (u : i < q.b.n) (y : IDs) :
    output (i,s,y) = ((s,y.push (q.name i)),6) := by
  simp only [output,Cost.bind,w.valid.readSlot u,Cost.frame,Cost.appendCell]

theorem output_all (w : Held p q s) (u : ∀ i ∈ L, i < q.b.n) (y : IDs) :
    Each.applyAll output L (s,y) = ((s,add q y L),7*L.length) := by
  induction L generalizing y with
  | nil => simp [Each.applyAll,ret,add]
  | cons i l ih =>
    rw [Each.applyAll,output_eq w (u _ List.mem_cons_self)]
    have h := ih (fun _ m => u _ (List.mem_cons_of_mem _ m)) (y.push (q.name i))
    simp only [Cost.bind,h,Prod.mk.injEq,true_and,List.length_cons,add,
      List.map_cons,Array.toList_push,List.append_assoc,List.singleton_append]
    omega

theorem copy_spec (w : Held p q s) (h : ∀ i ∈ L, i < q.b.n) (y : IDs) :
    copy (L.toArray,s,y) = ((L.toArray,s,add q y L),4+10*L.length) := by
  unfold copy
  rw [Each.run_eq,List.toList_toArray,output_all w h,List.size_toArray]
  simp only [Prod.mk.injEq,true_and]
  omega

theorem copy_array (w : Held p q s) (h : ∀ i ∈ U.toList, i < q.b.n) (y : IDs) :
    copy (U,s,y) = ((U,s,add q y U.toList),4+10*U.size) := by
  simpa using copy_spec w h y

theorem reached (w : Held p q s) (h : Touch.Result q.b.k (hits q.b i) q.free L P) :
    ∀ j ∈ L, j < q.b.n := fun _ u => w.targets _ ((h.hits _).mp u).2.2

theorem add_size (q : Card) (y : IDs) (L : List ℕ) : (add q y L).size = y.size+L.length := by
  simp [add]

theorem add_mem (q : Card) (y : IDs) (L : List ℕ) (a : ℕ) :
    a ∈ add q y L ↔ a ∈ y ∨ ∃ j ∈ L, q.name j = a := by simp [add]

end GMP.Search.Press

/-!
# Repeated mentions of one due graph need no duplicate filter
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}

variable {d x : ℕ} {J : Mini.Rel} {t₀ t₁ : Phase}

def Timed (q : Card) (d x : ℕ) (J : Mini.Rel) :=
  (front q d x J ∧ q.stage.Timely q.b) ∨ Stable q q.b.day 0 J

theorem Timed.mono (h : Timed q d x J) {I : Mini.Rel} (y : Included J I) : Timed q d x I :=
  h.imp (fun u => ⟨Cert.Front.mono u.1 y le_rfl,u.2⟩) (fun u => u.mono y le_rfl)

theorem silent (h : Phase.History b t₀ l t₁) (f : Cert.Firm b t₀) : l = [] ∧ Desk.clear t₁ = t₀ := by
  cases h with
  | halt =>
    have empty : t₀.due = fun _ _ => False := by
      ext i j
      exact iff_false_intro (f.1 i j)
    exact ⟨rfl,by rw [Desk.clear,← empty]⟩
  | next head =>
    cases head with
    | issue i j q => exact (f.2 ⟨_,i,_,j,q⟩).elim
    | merge _ _ _ q => exact (f.1 _ _ q.1.1.2).elim

theorem steady (w : Held p q s) (h : closed q) :
    ∃ z n, schedule p (s,q.b.up,q.b.day) = ((z,#[]),n) ∧ z.1 = s.1 ∧ Held p q z ∧ n ≤ 279 := by
  obtain ⟨g,a,t,n,y,j,w',v⟩ := calendar_spec w.ready w.stored 0
  obtain ⟨nil,eq⟩ := silent w' h
  have em : a = #[] := by simpa using nil
  subst a
  refine ⟨_,n+7,schedule_eq y,rfl,?_,?_⟩
  · rw [eq] at j
    exact w.set j
  change n+0*0+(226+0)*Orbit.credit q.b.k t.equiv q.scan t.issued ≤ _ at v
  have e : t.equiv = q.stage.equiv := by rw [← eq]; rfl
  have m : t.issued = q.stage.issued := by rw [← eq]; rfl
  rw [e,m] at v
  omega

theorem timed_spec (w : Held p q s) (h : Timed q d x J) (e : d < q.b.day) (r : ℕ) :
    ∃ z l t n, schedule p (s,q.b.up,q.b.day) = ((z,l),n) ∧ z.1 = s.1 ∧
      Held p (q.record t) z ∧ Stable (q.record t) q.b.day 0 (Cert.union J q.b l.toList) ∧
      Cert.Batch q.b q.stage.issued t.issued l.toList ∧
      n+r*l.size+amount (q.record t) r ≤ 279+amount q r := by
  rcases h with ⟨u,v⟩|g
  · exact morning w u e v r
  obtain ⟨z,n,y,c,k,l⟩ := steady w g.2
  refine ⟨z,#[],q.stage,n,y,c,k,g.mono (Cert.Batch.before q.b J []) le_rfl,.empty,?_⟩
  change n+r*0+amount q r ≤ _
  omega

end GMP.Search.Press

/-!
# Checked adapters for the four row events
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}
  {J I Y : Mini.Rel} {d x y : ℕ} {U V : IDs}

abbrev Dawn := (Bool × ℕ) × ℕ × Mail
abbrev TurnJob := (Bool × ℕ × ℕ) × ℕ × Mail
abbrev GrowJob := (Bool × ℕ) × ℕ × Mail × IDs
abbrev EnterJob := Label × ℕ × Mail

def beginDay (p : Library X) (z : Shelf X × Dawn) :=
  Cost.bind (Cost.frame (schedule p) (z.2.2,z.1,z.2.1)) fun y =>
  Cost.bind (route (y.2.2,y.2.1,y.1)) fun a =>
  ret (a.2.1,a.2.2.2)

def newTurn (p : Library X) (z : Shelf X × TurnJob) :=
  Cost.bind (Cost.frame (Docket.turn p) (z.2.2,z.1,z.2.1)) fun y =>
  Cost.bind (Cost.frame route (y.2.2.2,y.2.2.1,y.2.1,y.1)) fun a =>
  Cost.bind (route (a.1,a.2.2)) fun b =>
  ret (b.2.1,b.2.2.2)

def activation (p : Library X) (z : Shelf X × GrowJob) :=
  Cost.bind (Cost.frame (grow p) (z.2.2,z.1,z.2.1)) fun y =>
  Cost.bind (Cost.frame route ((y.2.2.2,y.1.2.2),y.2.2.1,y.2.1,y.1.1,y.1.2.1)) fun a =>
  Cost.bind (Cost.frame copy (a.2.2.2.2,a.1.1,a.2.2.1,a.1.2)) fun b =>
  ret (b.2.2.1,b.1,b.2.2.2)

def registration (p : Library X) (z : Shelf X × EnterJob) :=
  Cost.bind (Cost.frame (enroll p) (z.2.2,z.1,z.2.1)) fun y =>
  Cost.bind (Cost.frame route (y.2.2.1,y.2.2.2,y.2.1,y.1)) fun a =>
  ret (a.2.2.1,a.1,a.2.2.2.2)

theorem day_checked (p : Library X) : Checked Bit (beginDay p) := by
  unfold beginDay; certify_cost [schedule_checked p,route_checked (X:=X)]

theorem turn_checked (p : Library X) : Checked Bit (newTurn p) := by
  unfold newTurn; certify_cost [Docket.turn_checked p,route_checked (X:=X)]

theorem activation_checked (p : Library X) : Checked Bit (activation p) := by
  unfold activation; certify_cost [grow_checked p,route_checked (X:=X),copy_checked (X:=X)]

theorem registration_checked (p : Library X) : Checked Bit (registration p) := by
  unfold registration; certify_cost [enroll_checked p,route_checked (X:=X)]

def dayJob (p : Library X) : Folio.Job X Dawn Mail := ⟨_,day_checked p⟩
def turnJob (p : Library X) : Folio.Job X TurnJob Mail := ⟨_,turn_checked p⟩
def growJob (p : Library X) : Folio.Job X GrowJob (Mail × IDs) := ⟨_,activation_checked p⟩
def enterJob (p : Library X) : Folio.Job X EnterJob (ℕ × Mail) := ⟨_,registration_checked p⟩
def tagJob (p : Library X) : Folio.Job X (Bool × ℕ × ℕ) Bool := ⟨_,stamp_checked p⟩

end GMP.Search.Press

/-!
# Guarantees of the prepass and enrollment jobs
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}
  {J I Y : Mini.Rel} {d x y : ℕ} {U V : IDs}

attribute [local irreducible] schedule Docket.turn grow enroll route copy

noncomputable def debt (q : Card) (M : Mail) (r : ℕ) :=
  amount q (17+r) + r*length M

def combine (J Y : Mini.Rel) : Mini.Rel := fun i j => J i j ∨ Y i j

theorem day_pass (w : Held p q s) (h : Timed q d x J) (u : d < q.b.day) (g r : ℕ) (M : Mail) :
    ∃ z B t Y n, (dayJob p).run (s,(q.b.up,q.b.day),g,M) = ((z,B),n) ∧ z.1 = s.1 ∧
      Held p (q.record t) z ∧ Stable (q.record t) q.b.day 0 (combine J Y) ∧
      Delivers g q.b q.stage.issued t.issued Y M B ∧
      n+debt (q.record t) B r ≤ 285+debt q M r := by
  obtain ⟨z,l,t,n,e,k,y,s',b,c⟩ := timed_spec w h u (17+r)
  obtain ⟨i,a,v⟩ := route_spec y b.legal g M
  refine ⟨z,sent q.b g M l.toList,t,Cert.Line q.b l.toList,n+(i+0+1)+1,?_,k,y,s',emitted b,?_⟩
  · change route (l,z,g,M) = ((l,z,g,sent q.b g M l.toList),i) at a
    simp only [dayJob,beginDay,Cost.bind,Cost.frame,e,a,ret]
  rw [Nat.add_mul 17] at c
  unfold debt
  rw [sent_length,Array.length_toList,Nat.mul_add]
  omega

variable {m : Sample} {mode : Mode}

def insertion (p : Library X) (k h r : ℕ) :=
  entryPrice p k h (17+r) + 331 + r

theorem register_pass (w : Held p q s) (e : Stable q d x J)
    (g a r : ℕ) (m : Sample) (depth : q.b.k ≤ 2^h) (space : q.b.n+1 < q.b.k)
    (ok : Allowed q.b.k m) (f : mode.ok (q.more a m) d q.b.n) (M : Mail) :
    ∃ z B t n, (enterJob p).run (s,label q.b.up h a m mode,g,M) = ((z,q.b.n,B),n) ∧
      z.1 = s.1 ∧ Held p ((q.file a m mode).record t) z ∧
      Stable ((q.file a m mode).record t) d x J ∧
      Delivers g (q.file a m mode).b q.stage.issued t.issued (fun _ _ => False) M B ∧
      n+debt ((q.file a m mode).record t) B r ≤ insertion p q.b.k h r + debt q M r := by
  obtain ⟨z,l,t,n,e,k,y,s',b,o,c⟩ := enroll_spec w e a m (17+r) depth space ok f
  obtain ⟨i,a₀,v⟩ := route_spec y b.legal g M
  refine ⟨z,sent (q.file a m mode).b g M l.toList,t,n+(i+0+1)+1,?_,k,y,s',
    no_letters b (fun _ k => o _ (by simpa using k)),?_⟩
  · change route (l,z,g,M) = ((l,z,g,sent (q.file a m mode).b g M l.toList),i) at a₀
    simp only [enterJob,registration,Cost.bind,Cost.frame,e,a₀,ret]
  rw [Nat.add_mul 17] at c
  unfold debt insertion
  rw [sent_length,Array.length_toList,Nat.mul_add]
  omega

end GMP.Search.Press

/-!
# A high turn emits only its own reports
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}
  {J I Y : Mini.Rel} {d x y : ℕ} {U V : IDs}

attribute [local irreducible] schedule Docket.turn grow enroll route copy

theorem Delivers.thenQuiet {N : Mail} {R T : Mini.Rel}
    (h : Delivers g b R I Y M M') (w : Delivers g b I T (fun _ _ => False) M' N) :
    Delivers g b R T Y M N := by
  refine ⟨fun _ p => w.preserve _ (h.preserve _ p),fun i j z => w.prior i j (h.prior i j z),
    ?_,?_,?_,h.legal⟩
  · intro i j t
    rcases w.booked _ _ t with u|p
    · exact (h.booked _ _ u).imp_right (w.preserve _)
    exact .inr p
  · intro d g' i j t
    rcases w.sound t with q|q
    · exact (h.sound q).imp_right (fun x => ⟨x.1,w.prior _ _ x.2.1,x.2.2⟩)
    exact .inr q
  intro e
  simp [w.appears,h.appears]

theorem high_pass (w : Held p q s) (e : Stable q q.b.day x J)
    (h : NewHigh q i x) (g r : ℕ) (M : Mail) :
    ∃ z B t C Y n, (turnJob p).run (s,(q.b.up,q.b.day,i),g,M) = ((z,B),n) ∧
      z.1 = s.1 ∧ Held p ((q.openAt true i).replace t C) z ∧
      Stable ((q.openAt true i).replace t C) q.b.day (q.b.index i) (combine J Y) ∧
      Delivers g (alter q.b true i) q.stage.issued t.issued Y M B ∧
      (∀ x y, Y x y → q.b.index i = x) ∧
      n+debt ((q.openAt true i).replace t C) B r ≤ 571+debt q M r := by
  obtain ⟨z,a,l,t,C,n,eq,k,y,s',b,o,b',v,c⟩ := Docket.turn_spec w e h (17+r)
  let A := sent (alter q.b true i) g M a.toList
  obtain ⟨m,u,f⟩ := route_spec y b.legal g M
  obtain ⟨m',u',f'⟩ := route_spec y b'.legal g A
  have del : Delivers g (alter q.b true i) q.stage.issued q.stage.issued
      (Cert.Line q.b a.toList) M A := emitted b
  refine ⟨z,sent (alter q.b true i) g A l.toList,t,C,Cert.Line q.b a.toList,
    n+(m+(m'+0+1)+1)+1,?_,k,y,s',del.thenQuiet
      (no_letters b' (fun _ k => v _ (by simpa using k))),?_,?_⟩
  · change route (a,z,g,M) = ((a,z,g,A),m) at u
    change route (l,z,g,A) = ((l,z,g,sent (alter q.b true i) g A l.toList),m') at u'
    simp only [turnJob,newTurn,Cost.bind,Cost.frame,eq,u,u',ret]
  · rintro x y ⟨j,k,z,rfl,rfl⟩
    have r : j = i := (o _ (by simpa [Offered] using z : (true,q.b.day,j,k) ∈ a)).2
    rw [r]
  rw [Nat.mul_add (17+r),Nat.add_mul 17 r a.size,Nat.add_mul 17 r l.size] at c
  unfold debt A
  rw [sent_length,sent_length,Array.length_toList,Array.length_toList,Nat.mul_add,Nat.mul_add]
  omega

end GMP.Search.Press

/-!
# Reading all unreached targets in a new low column
-/

namespace GMP.Search.Press

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {k i j n r K h f g a : ℕ} {v : Bool} {b c : System} {u t : Signal}
  {l : List Signal} {M M' : Mail} {A : Events} {e : Post.Ticket}
  {J I Y : Mini.Rel} {d x y : ℕ} {U V : IDs}

attribute [local irreducible] schedule Docket.turn grow enroll route copy

structure Reached (q : Card) (i : ℕ) (U V : IDs) (P : Pred) : Prop where
  outputs : ∀ a, a ∈ V ↔ a ∈ U ∨ ∃ j, hits q.b i j ∧ q.free j ∧ q.name j = a
  left : ∀ j, P j ↔ q.free j ∧ ¬ hits q.b i j

theorem reached_at {l : List ℕ} {P : Pred} (w : Held p q s)
    (h : Touch.Result q.b.k (hits q.b i) q.free l P) (U : IDs) :
    Reached q i U (add q U l) P := by
  have gt : ∀ j, j ∈ l ↔ hits q.b i j ∧ q.free j :=
    fun j => (h.hits _).trans (and_iff_right_of_imp (fun x =>
      (w.targets j x.2).trans_le w.good.size))
  refine ⟨fun a => ?_,fun j => ?_⟩
  · rw [add_mem]
    exact or_congr Iff.rfl (exists_congr fun j => by rw [gt,and_assoc])
  rw [h.left,gt]
  exact and_congr_right (fun y => by rw [and_iff_left y])

theorem low_pass (w : Held p q s) (e : Stable q d x J)
    (h : FreshLamp q d false i) (g r : ℕ) (M : Mail) (U : IDs) :
    ∃ z B V t P n, (growJob p).run (s,(q.b.up,i),g,M,U) = ((z,B,V),n) ∧
      z.1 = s.1 ∧ Held p (((q.openAt false i).record t).track P) z ∧
      Stable (((q.openAt false i).record t).track P) d x J ∧
      Delivers g (alter q.b false i) q.stage.issued t.issued (fun _ _ => False) M B ∧
      Reached q i U V P ∧
      n+debt (((q.openAt false i).record t).track P) B r+r*V.size ≤
        399+debt q M r+r*U.size := by
  obtain ⟨z,a,l,t,P,n,eq,k,y,s',b,o,h',c⟩ := Docket.grow_spec w e h (17+r)
  obtain ⟨m,u,f⟩ := route_spec y b.legal g M
  have w' := reached w h'
  have v : copy (l,z,U) = ((l,z,add q U l.toList),4+10*l.size) := copy_array (U:=l) y w' U
  refine ⟨z,sent (alter q.b false i) g M a.toList,add q U l.toList,t,P,
    n+(m+((4+10*l.size)+0+1)+1)+1,?_,k,y,s',
    no_letters b (fun _ k => o _ (by simpa using k)),reached_at w h' U,?_⟩
  · change route (a,z,g,M) = ((a,z,g,sent (alter q.b false i) g M a.toList),m) at u
    simp only [growJob,activation,Cost.bind,Cost.frame,eq,u,v,ret]
  rw [Nat.mul_add (17+r),Nat.add_mul 17 r a.size,Nat.add_mul 17 r l.size] at c
  unfold debt
  rw [sent_length,add_size,Array.length_toList,Array.length_toList,Nat.mul_add,Nat.mul_add]
  change n+(m+((4+10*l.size)+0+1)+1)+1+
    (amount (((q.openAt false i).replace t q.scan).track P) (17+r)+_)+_ ≤ _
  omega

end GMP.Search.Press

