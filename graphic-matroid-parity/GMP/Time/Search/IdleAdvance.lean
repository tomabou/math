import GMP.Time.Search.TurnFinish

/-!
# Draining the intervening ticks of an even calendar day
-/

namespace GMP.Search.Idle

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

def check (z : Calendar.Request X) := Deck.bound z.2.2.1

def step (lib : Desk.Library X) (z : Calendar.Request X) : Run (Calendar.Request X × Bool) :=
  Cost.bind (Cost.frame (Calendar.tick lib) (z.1,z)) fun t =>
  Cost.bind (Cost.eq t.2.2.1 0) fun b => ret ((t.1,t.2.1),b)

def run (lib : Desk.Library X) := Cycle.run check (step lib)

theorem check_expr : Expr Bit (check (X:=X)) := by
  certify_cost [Deck.bound_expr]

theorem step_checked (lib : Desk.Library X) : Checked Bit (step lib) := by
  certify_cost [Calendar.tick_checked lib]

theorem checked (lib : Desk.Library X) : Checked Bit (run lib) :=
  Cycle.checked check_expr (step_checked lib)

theorem step_eq (h : Calendar.tick lib (Calendar.request E V) = ((V'.data,i,Q),c)) :
    step lib (Calendar.request E V) = ((Calendar.request E V',decide (i=0)),c+3) := by
  simp only [step,Cost.bind,Cost.frame,h,Cost.eq,ret]
  rfl

end GMP.Search.Idle

/-!
# Preserving the active lower endpoints while draining an even day
-/

namespace GMP.Search.Idle

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

def Valid (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (d : ℕ) (L : ℕ → Prop) (V : Calendar.Clock X) : Prop :=
  Calendar.OK lib E B V ∧ V.d = d ∧ V.C.L = L

theorem round (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (d : ℕ) (L : ℕ → Prop) :
    Cycle.Round (step lib) (Calendar.request E) (fun V => V.R.steps)
      (Calendar.funds lib E B) (Valid lib E B d L) Calendar.Clock.quiet 19 where
  next := by
    intro V h
    rcases Calendar.tick_spec h.1 with ⟨z,a⟩|⟨U,i,Q,c,s,t⟩
    · exact .inl ⟨_,_,step_eq a,h,z,le_rfl⟩
    right
    have e := step_eq s
    rw [decide_eq_false t.positive] at e
    refine ⟨_,_,e,⟨t.ok,t.covered.day.trans h.2.1,t.covered.low.trans h.2.2⟩,
      Nat.lt_of_succ_le t.decrease.le,?_⟩
    have p := t.paid
    omega

theorem spec (w : Calendar.OK lib E B V) :
    ∃ V' c, run lib (Calendar.request E V) = (Calendar.request E V',c) ∧
      Calendar.OK lib E B V' ∧ V'.d = V.d ∧ V'.C.L = V.C.L ∧ V'.quiet ∧
      c + Calendar.funds lib E B V' ≤ 28 + Calendar.funds lib E B V := by
  obtain ⟨fuel,cost⟩ := w.deck.bound
  obtain ⟨U,c,e,⟨a,b,h⟩,z,p⟩ :=
    (round lib E B V.d V.C.L).finish (check:=check) (bound:=7) V
      ⟨w,rfl,rfl⟩ (Nat.lt_of_succ_le fuel) cost.le
  exact ⟨U,c,e,a,b,h,z,p⟩

end GMP.Search.Idle

/-!
# Scalar control for changing the active day
-/

namespace GMP.Search.Idle

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

abbrev Input (X : Type) := ((ℕ × ℕ) × Frost.Fields) × Calendar.Data X

def input (E : District.Config) (k r : ℕ) (V : Calendar.Clock X) : Input X :=
  (((k,r),Turns.fields E),V.data)

def warm (lib : Desk.Library X) (z : Input X) : Run (Input X) :=
  Cost.branch (Cost.eq z.1.1.1 0) (fun _ => ret z) (fun _ =>
    Cost.bind (Cost.mul 2 z.1.1.1) fun j =>
    Cost.bind (Cost.frame (Calendar.dawn lib) (z.1,((j,z.1.2.2.2),z.1.1.2),z.2)) fun u =>
    Cost.bind (Cost.frame (run lib) (u.1,u.1.2.2,u.2)) fun t => ret (t.1,t.2.2))

def beginDay (lib : Desk.Library X) (z : Input X) : Run (Calendar.Data X) :=
  Cost.bind (Cost.mul 2 z.1.1.1) fun j =>
  Cost.bind (Cost.add j 1) fun d =>
  Calendar.dawn lib (((d,z.1.2.2.2),z.1.1.2),z.2)

def advance (lib : Desk.Library X) (z : Input X) : Run (Calendar.Data X) :=
  Cost.branch (Cost.lt z.1.1.1 z.1.2.1.2)
    (fun _ => Cost.bind (warm lib z) (beginDay lib))
    (fun _ => ret z.2)

theorem warm_checked (lib : Desk.Library X) : Checked Bit (warm lib) := by
  certify_cost [Calendar.dawn_checked lib,checked lib]

theorem beginDay_checked (lib : Desk.Library X) : Checked Bit (beginDay lib) := by
  certify_cost [Calendar.dawn_checked lib]

theorem advance_checked (lib : Desk.Library X) : Checked Bit (advance lib) := by
  certify_cost [warm_checked lib,beginDay_checked lib]

end GMP.Search.Idle

/-!
# The even date is exhausted between two consecutive odd dates
-/

namespace GMP.Search.Idle

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

attribute [local irreducible] Calendar.dawn run

theorem warm_zero (lib : Desk.Library X) (E : District.Config) (r : ℕ) (V : Calendar.Clock X) :
    warm lib (input E 0 r V) = (input E 0 r V,2) := by
  simp only [warm,input,Cost.eq,Cost.branch,decide_true,ite_true,ret]

theorem warm_next {U : Calendar.Clock X} (h : k ≠ 0)
    (a : Calendar.dawn lib (((2*k,E.limit),r),V.data) = (U.data,i))
    (b : run lib (Calendar.request E U) = (Calendar.request E V',j)) :
    warm lib (input E k r V) = (input E k r V',i+j+6) := by
  simp only [Calendar.request] at b
  have w : Cost.eq k 0 = (false,1) := Prod.ext (decide_eq_false h) rfl
  simp only [warm,input,Turns.fields,w,Cost.branch,
    Bool.false_eq_true,ite_false,Cost.bind,Cost.frame,Cost.mul,a,b,ret]
  congr 1
  omega

theorem warm_spec (w : Calendar.OK lib E B V) (z : V.quiet) (p : 0 < r)
    (a : E.limit ≤ Radix.limit r) (v : V.d = 2*k-1) (limit : 2*k < E.limit) :
    ∃ V' c, warm lib (input E k r V) = (input E k r V',c) ∧
      Calendar.OK lib E B V' ∧ V'.d = 2*k ∧ V'.C.L = V.C.L ∧ V'.quiet ∧
      c + Calendar.funds lib E B V' ≤ Calendar.fee r + 34 + Calendar.funds lib E B V := by
  by_cases h : k = 0
  · subst k
    exact ⟨_,_,warm_zero lib E r V,w,v,rfl,z,Nat.add_le_add_right (by omega) _⟩
  obtain ⟨U,i,hi,si⟩ := Calendar.dawn_spec w z (by omega : V.d < 2*k) limit
    (fun _ _ _ _ e => by omega) p a
  obtain ⟨V',j,hj,ok,d,l,o,p'⟩ := spec si.ok
  refine ⟨_,_,warm_next h hi hj,ok,d.trans si.day,l.trans (congrArg Stall.Marks.L si.marks),o,?_⟩
  have := si.paid
  omega

end GMP.Search.Idle

/-!
# The actual day saturates once no search level is legal
-/

namespace GMP.Search.Idle

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

attribute [local irreducible] Calendar.dawn warm

theorem advance_last (lib : Desk.Library X) (V : Calendar.Clock X) (r : ℕ)
    (h : E.bound ≤ k) : advance lib (input E k r V) = (V.data,2) := by
  have t : Cost.lt k E.bound = (false,1) := Prod.ext (decide_eq_false h.not_gt) rfl
  simp only [advance,input,Turns.fields,t,Cost.branch,Bool.false_eq_true,ite_false,ret]

theorem advance_next {U : Calendar.Clock X} (h : k < E.bound)
    (a : warm lib (input E k r V) = (input E k r U,i))
    (b : Calendar.dawn lib (((2*k+1,E.limit),r),U.data) = (V'.data,j)) :
    advance lib (input E k r V) = (V'.data,i+j+7) := by
  have t : Cost.lt k E.bound = (true,1) := Prod.ext (decide_eq_true h) rfl
  simp only [input,Turns.fields] at a
  simp only [advance,input,Turns.fields,t,Cost.branch,ite_true,Cost.bind,Cost.mul,Cost.add,
    a,beginDay,b]
  congr 1
  omega

def date (E : District.Config) (k : ℕ) := 2*min k E.bound - 1

structure ValidRadix (E : District.Config) (r : ℕ) : Prop where
  positive : 0 < r
  enough : E.limit ≤ Radix.limit r
  dates : 2*E.bound ≤ E.limit

structure Change (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (V V' : Calendar.Clock X) (k r c : ℕ) : Prop where
  clock : Calendar.OK lib E B V'
  day : V'.d = date E (k+1)
  low : V'.C.L = V.C.L
  zero : k < E.bound → V'.x = 0
  quiet : E.bound ≤ k → V'.quiet
  paid : c + Calendar.funds lib E B V' ≤ 2*Calendar.fee r+41+Calendar.funds lib E B V

theorem advance_spec (w : Calendar.OK lib E B V) (z : V.quiet)
    (price : ValidRadix E r) (v : V.d = date E k) :
    ∃ V' c, advance lib (input E k r V) = (V'.data,c) ∧ Change lib E B V V' k r c := by
  unfold date at v
  rcases lt_or_ge k E.bound with h|h
  · have := price.dates
    obtain ⟨U,i,hi,ui,s,l,o,p⟩ :=
      warm_spec w z price.positive price.enough (by omega : V.d = 2*k-1) (by omega)
    obtain ⟨W,j,hj,e⟩ := Calendar.dawn_spec ui o (by omega : U.d < 2*k+1)
      (by omega) (fun _ _ _ _ e => by omega) price.positive price.enough
    refine ⟨_,_,advance_next h hi hj,e.ok,?_,(congrArg Stall.Marks.L e.marks).trans l,
      fun _ => e.cursor,fun hs => (h.not_ge hs).elim,?_⟩
    · rw [e.day,date]; omega
    have := e.paid
    omega
  refine ⟨_,_,advance_last lib V r h,w,by unfold date; omega,rfl,
    fun t => (h.not_gt t).elim,fun _ => z,?_⟩
  omega

end GMP.Search.Idle

