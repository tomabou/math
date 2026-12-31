import Rank2.Forest.Route

/-! Direct field evaluation of sparse expressions. All operand lookups
are charged separately. A polynomial of bounded weight therefore costs
a constant number of observations, even on a partially materialized table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Code Run

abbrev Reader (A : Wire) (α : Type) := α → Code A Scalar

variable {A B : Wire} {α K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {x : A K} {v : α → K} {q : Reader A α} {w h n : ℕ}

def Supplies (g : Gauge K) (q : Reader A α) (x : A K) (v : α → K) (w h : ℕ) :=
  ∀ a, Gives g (q a) x (v a) w h

def signs (b : Bool) : Code A Scalar :=
  if b then .sub (.lit false) (.lit true) else .lit true

theorem signs_ok (g : Gauge K) (x : A K) (b : Bool) : Gives g (signs b) x (sign b) 3 7 := by
  cases b
  · exact (Gives.one g x).weaken (by decide) (by decide)
  · rw [sign,ite_eq_left rfl,← zero_sub]
    exact (Gives.zero g x).sub (Gives.one g x)

def factors (q : Reader A α) : List α → Code A Scalar
  | [] => .lit true
  | p::l => .mul (q p) (factors q l)

theorem factors_ok (hq : Supplies g q x v w h) (l : List α) :
    Gives g (factors q l) x (l.map v).prod (l.length*(w+1)+1) (l.length*(h+2)+2) := by
  induction l with
  | nil => simpa [factors] using Gives.one g x
  | cons p l ih =>
    rw [factors,List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    exact ((hq p).mul ih).weaken (by omega) (by omega)

def Term.eval (q : Reader A α) (t : Term α) :=
  Code.mul (signs t.neg) (Circuit.factors q t.factors)

theorem Term.eval_ok (hq : Supplies g q x v w h) (t : Term α) :
    Gives g (t.eval q) x (t.value v) (t.weight*(w+1)+3) (t.weight*(h+2)+7) := by
  refine ((signs_ok g x t.neg).mul (factors_ok hq t.factors)).weaken ?_ ?_
  all_goals unfold weight; ring_nf; omega

def Sum.eval (q : Reader A α) (s : Sum α) := Code.sumList (Term.eval q) s.terms

theorem Sum.eval_ok (hq : Supplies g q x v w h) (s : Sum α) :
    Gives g (s.eval q) x (s.value v) (s.weight*(w+3)+1) (s.weight*(h+7)+2) := by
  unfold Sum.eval Sum.value Sum.weight
  induction s.terms with
  | nil => simpa [Code.sumList] using Gives.zero g x
  | cons p l ih =>
    rw [Code.sumList,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    refine ((Term.eval_ok hq p).add ih).weaken ?_ ?_
    all_goals unfold Term.weight; ring_nf; omega

theorem Sum.eval_bound (hq : Supplies g q x v w h) {s : Sum α} (hs : s.weight ≤ n) :
    Gives g (s.eval q) x (s.value v) (n*(w+3)+1) (n*(h+7)+2) :=
  (eval_ok hq s).weaken (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)

theorem Sum.flag_bound (hq : Supplies g q x v w h) {s : Sum α} (hs : s.weight ≤ n) :
    Meets ((Branch.nz (s.eval q)).run (height g) x) (decide (s.value v ≠ 0))
      (n*(w+3)+4) (n*(h+7)+2) := Branch.nz_meets (eval_bound hq hs)

def values (q : Reader A α) : List (Sum α) → Code A Scalar
  | [] => .lit true
  | p::l => .mul (p.eval q) (values q l)

theorem values_ok (hq : Supplies g q x v w h) (l : List (Sum α)) :
    Gives g (values q l) x (score v l) (size l*(w+3)+1) (size l*(h+7)+2) := by
  induction l with
  | nil => simpa [values,size,score] using Gives.one g x
  | cons p l ih =>
    rw [values,score_cons,size_cons]
    exact ((Sum.eval_ok hq p).mul ih).weaken (by ring_nf; omega) (by ring_nf; omega)

def Test.eval (q : Reader A α) (t : Test α) : Code A Scalar :=
  .add (values q t.first) (.mul (signs t.negate) (values q t.second))

theorem Test.eval_ok (hq : Supplies g q x v w h) (t : Test α) :
    Gives g (t.eval q) x (t.value v) (t.weight*(w+3)) (t.weight*(h+7)) :=
  ((values_ok hq t.first).add ((signs_ok g x t.negate).mul (values_ok hq t.second))).weaken
    (by unfold weight; ring_nf; omega) (by unfold weight; ring_nf; omega)

end Rank2.Forest.Circuit
