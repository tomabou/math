import GMP.Time.Search.CycleUnit

/-!
# A checked pass over the ordered appointments of one day
-/

namespace GMP.Search.Turns

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

def fields (E : District.Config) : Frost.Fields :=
  ((E.radius,E.bound),E.pitch,E.limit)

abbrev Table (X : Type) := Frost.Fields × Schedule.Clock × Calendar.Data X × Shelf JoinKey
abbrev Draw (X : Type) :=
  (Frost.Fields × Schedule.Clock × Shelf JoinKey) × Calendar.Reply X

def live {K : Type} (s : Shelf K) :=
  Cost.bind (Cost.size s.1) (Cost.lt s.2)

theorem live_expr {K : Type} : Expr Bit (live (K:=K)) := by certify_cost

theorem live_eq {K : Type} (s : Shelf K) :
    live s = (decide (s.2 < s.1.size),3) := rfl

def take (z : Draw X) : Run (Table X × Bool) :=
  Cost.branch (Cost.eq z.2.2.1 0)
    (fun _ => ret ((z.1.1,z.1.2.1,z.2.1,z.1.2.2),true))
    (fun _ =>
      Cost.bind (Cost.frame Judges.high ((z.1.1,z.2.1),z.1.1.1.2,
        (z.1.2.1,z.1.1.2.1,z.2.1.2.2.2),z.2.2.2)) fun t =>
      ret ((t.1.1,t.2.1.1,t.1.2,t.2.2,0),false))

def step (lib : Desk.Library X) (z : Table X) : Run (Table X × Bool) :=
  Cost.branch (live z.2.2.2)
    (fun _ => ret (z,true))
    (fun _ =>
      Cost.bind (Cost.frame (Calendar.tick lib)
        ((z.1,z.2.1,z.2.2.2),z.1.2,z.2.2.1)) take)

def check (z : Table X) := Deck.bound z.2.2.1.2.1

def run (lib : Desk.Library X) := Cycle.run check (step lib)

theorem take_checked : Checked Bit (take (X:=X)) := by
  certify_cost [Judges.high_checked]

theorem step_checked (lib : Desk.Library X) : Checked Bit (step lib) := by
  certify_cost [live_expr (K:=JoinKey),Calendar.tick_checked lib,take_checked (X:=X)]

theorem check_expr : Expr Bit (check (X:=X)) := by
  certify_cost [Deck.bound_expr]

theorem checked (lib : Desk.Library X) : Checked Bit (run lib) :=
  Cycle.checked check_expr (step_checked lib)

end GMP.Search.Turns

/-!
# Program equations for committed, empty and continued upper turns
-/

namespace GMP.Search.Turns

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

abbrev State (X : Type) := Calendar.Clock X × Shelf JoinKey

def encode (E : District.Config) (k : ℕ) (q : Change.Core) (s : State X) : Table X :=
  (fields E,(k,q),s.1.data,s.2)

theorem stop (lib : Desk.Library X) (E : District.Config) (k : ℕ) (q : Change.Core)
    (V : Calendar.Clock X) (h : D.2 < D.1.size) :
    step lib (encode E k q (V,D)) = ((encode E k q (V,D),true),4) := by
  simp only [step,encode,live_eq,Cost.branch,ret,decide_eq_true h,ite_true]

theorem finish (E : District.Config) (k : ℕ) (q : Change.Core)
    (h : D.2 = D.1.size)
    (t : Calendar.tick lib (Calendar.request E V) = ((V.data,0,#[]),13)) :
    step lib (encode E k q (V,D)) = ((encode E k q (V,D),true),20) := by
  simp only [Calendar.request] at t
  simp only [step,encode,fields,live_eq,Cost.branch,ret,h,lt_self_iff_false,decide_false,
    Bool.false_eq_true,ite_false,Cost.bind,Cost.frame,t,take,Cost.eq,decide_true,ite_true]

theorem more {Z : Array JoinKey} (eq : E.bound = Tree.capacity n m)
    (h : D.2 = D.1.size) (p : i ≠ 0)
    (s : Calendar.tick lib (Calendar.request E V) = ((V'.data,i,Q),c))
    (t : Judges.high (Tree.capacity n m,((k,q),E.pitch,V'.x),Q) =
      ((((k,q),E.pitch,V'.x),Z),j)) :
    step lib (encode E k q (V,D)) = ((encode E k q (V',(Z,0)),false),c+j+8) := by
  simp only [Calendar.request] at s
  have u : V'.data.2.2.2 = V'.x := rfl
  simp only [step,encode,fields,live_eq,Cost.branch,ret,h,lt_self_iff_false,decide_false,
    Bool.false_eq_true,ite_false,Cost.bind,Cost.frame,s,take,Cost.eq,decide_eq_false p,u,eq,t]
  congr 1
  omega

end GMP.Search.Turns

/-!
# Inductive invariant for the upper event loop
-/

namespace GMP.Search.Turns

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

def Valid (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (L : ℕ → Prop) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (q : Change.Core) (Z : State X) : Prop :=
  Day lib E B Z.1 G s k t f q ∧ Wind G s k t f E.pitch Z.1.x Z.2 ∧ Z.1.C.L = L

def Done (Z : State X) : Prop := suffix Z.2 = [] → Z.1.quiet

noncomputable def balance (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (Z : State X) :=
  Calendar.funds lib E B Z.1 + upperPay G s k t Z.2

theorem round (lib : Desk.Library X) (B : District.Book) (L : ℕ → Prop)
    (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (q : Change.Core)
    (eq : E.bound = Tree.capacity n m) :
    Cycle.Round (step lib) (encode E k q) (fun Z => Z.1.R.steps)
      (balance lib E B G s k t) (Valid lib E B L G s k t f q) Done 23 where
  next := by
    rintro ⟨V,D⟩ hv
    have ⟨d,wind,lo⟩ := hv
    have h : D.2 ≤ D.1.size := wind.clean.bound
    rcases h.lt_or_eq with h' | h'
    · left
      refine ⟨_,_,stop lib E k q V h',hv,?_,?_⟩
      · intro e
        exact False.elim (h'.ne ((Tolls.right _ _ h).mp e))
      exact Nat.add_le_add_right (by decide) _
    have empty : suffix D = [] := (Tolls.right _ _ h).mpr h'
    rcases Calendar.tick_spec d.clock with ⟨z,atEnd⟩|⟨V',i,Q,c,s₁,a⟩
    · exact .inl ⟨_,_,finish E k q h' atEnd,hv,fun _ => z,le_rfl⟩
    obtain ⟨Z,j,s₂,d',w',p⟩ := d.deliver a wind empty
    right
    refine ⟨_,_,more eq h' a.positive s₁ s₂,⟨d',w',a.covered.low.trans lo⟩,
      Nat.lt_of_succ_le a.decrease.le,?_⟩
    change c+j+8+4+(Calendar.funds lib E B V' + upperPay G s k t (Z,0)) ≤
      Calendar.funds lib E B V + upperPay G s k t D
    dsimp only at p
    omega

end GMP.Search.Turns

/-!
# Correct and charged search up to the next upper offer
-/

namespace GMP.Search.Turns

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards Temporal

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

theorem spec (d : Day lib E B V G s k t f q)
    (wind : Wind G s k t f E.pitch V.x D) (eq : E.bound = Tree.capacity n m) :
    ∃ V' D' c, run lib (encode E k q (V,D)) = (encode E k q (V',D'),c) ∧
      Day lib E B V' G s k t f q ∧ Wind G s k t f E.pitch V'.x D' ∧
      V'.C.L = V.C.L ∧ (suffix D' = [] → V'.quiet) ∧
      c + (Calendar.funds lib E B V' + upperPay G s k t D') ≤
        32 + (Calendar.funds lib E B V + upperPay G s k t D) := by
  obtain ⟨fuel,cost⟩ := d.clock.deck.bound
  obtain ⟨⟨V',D'⟩,c,e,⟨d',w',low⟩,z,p⟩ :=
    (round lib B V.C.L G s k t f q eq).finish (check:=check) (bound:=7) (V,D)
      ⟨d,wind,rfl⟩ (Nat.lt_of_succ_le fuel) cost.le
  exact ⟨V',D',c,e,d',w',low,z,p⟩

end GMP.Search.Turns

