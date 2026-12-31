import Rank2.Merge.Number
import Rank2.Internal.PowerF
import Rank2.Internal.Cost
import Rank2.Fast.Vector
import Rank2.Merge.Contract
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! One indeterminate. Fixed-size bordered determinants are computed by
the Leibniz formula with polynomial entries. All coefficients are computed
in the input field, including in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

namespace Formula
variable {A : Wire} {I : Type} [DecidableEq K]

def sumP (f : I → PowerF A) : List I → PowerF A
  | [] => .fixed (.lit false)
  | i::l => .add (f i) (sumP f l)
def prodP (f : I → PowerF A) : List I → PowerF A
  | [] => .fixed (.lit true)
  | i::l => .mul (f i) (prodP f l)

theorem sum_at (f : I → PowerF A) (l : List I) (x : A K) (z : K) :
    (sumP f l).atValue x z = (l.map fun i => (f i).atValue x z).sum := by
  induction l <;> simp [sumP, *]

theorem prod_at (f : I → PowerF A) (l : List I) (x : A K) (z : K) :
    (prodP f l).atValue x z = (l.map fun i => (f i).atValue x z).prod := by
  induction l <;> simp [prodP, *]

variable [Fintype I] [DecidableEq I]

def signed (σ : Equiv.Perm I) : PowerF A :=
  if σ.sign = 1 then .fixed (.lit true)
  else .sub (.fixed (.lit false)) (.fixed (.lit true))

variable [Online.Numbered I]

def detP (f : I → I → PowerF A) : PowerF A :=
  sumP (fun σ : Equiv.Perm I => (signed σ).mul
    (prodP (fun i => f (σ i) i) (indices I))) (indices (Equiv.Perm I))

theorem det_at (f : I → I → PowerF A) (x : A K) (z : K) :
    (detP f).atValue x z = (Matrix.of fun i j => (f i j).atValue x z).det := by
  rw [detP,sum_at,Matrix.det_apply']
  rw [total]
  simp only [prod_at,product,PowerF.at_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or σ.sign with e|e <;> simp [signed,e]

omit [Fintype I] [DecidableEq I] [Online.Numbered I] in
theorem sum_bound (f : I → PowerF A) (l : List I) (h : ∀ i, (f i).bound ≤ n) :
    (sumP f l).bound ≤ n := by
  induction l <;> simp [sumP, PowerF.bound, *]

omit [Fintype I] [DecidableEq I] [Online.Numbered I] in
theorem prod_bound (f : I → PowerF A) (l : List I) (h : ∀ i, (f i).bound ≤ 1) :
    (prodP f l).bound ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [prodP,PowerF.bound,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add ih (h i)

theorem det_bound (f : I → I → PowerF A) (h : ∀ i j, (f i j).bound ≤ 1) :
    (detP f).bound ≤ Online.Numbered.size I := by
  apply sum_bound
  intro σ
  have he : (signed σ : PowerF A).bound = 0 := by
    unfold signed
    split <;> rfl
  rw [PowerF.bound,he,Nat.zero_add]
  exact (prod_bound _ (indices I) (fun i => h (σ i) i)).trans_eq List.length_ofFn

end Formula
abbrev Test (c : ℕ) := Both (Base 1 c)
  (Both Scalar (Both (Table (Block 1 c) Scalar) (Table (Block 1 c) Scalar)))

namespace Test
variable [DecidableEq K]

def step (c : ℕ) : PowerF (Test c) := .sub .variableX (.fixed (.atIdx (.seq .fst .fst) 0))

def border : Block 1 c ⊕ Unit → Block 1 c ⊕ Unit → PowerF (Test c)
  | .inl i, .inl j => .sub (.fixed (.lit (decide (i = j))))
      (.mul (.fixed (.get (.seq .fst .snd) i j)) (step c))
  | .inl i, .inr _ => .fixed (.atIdx (.seq .snd (.seq .snd .snd)) i)
  | .inr _, .inl j => .sub (.fixed (.lit false))
      (.mul (.fixed (.atIdx (.seq .snd (.seq .snd .fst)) j)) (step c))
  | .inr _, .inr _ => .fixed (.seq .snd .fst)

def size (c : ℕ) := c+2

theorem border_bound (c : ℕ) : (Formula.detP (border (c:=c))).bound < size c := by
  apply lt_of_le_of_lt (Formula.det_bound _ _)
  · change 1*c+1 < c+2
    omega
  · intro i j
    cases i <;> cases j <;> simp [border,step,PowerF.bound]

def coefficients (c : ℕ) : Code (Test c) (Point (size c)) :=
  (Formula.detP border).vector (size c)

def pivot (a : Base 1 c K) (t : K) := 1 - Matrix.of a.2 * delta c a.1 (fun _ => t)

def form (a : Test c K) (t : K) :=
  Matrix.fromBlocks (pivot a.1 t) (replicateCol Unit a.2.2.2)
    (-(replicateRow Unit a.2.2.1 * delta c a.1.1 (fun _ => t)))
    (Matrix.of fun _ : Unit => fun _ : Unit => a.2.1)

theorem compute (a : Test c K) (t : K) :
    (poly (val (coefficients c) a)).eval t = (form a t).det := by
  rw [eval_poly,coefficients,PowerF.vector_ok _ (border_bound c)]
  change (Formula.detP border).atValue a t = _
  rw [Formula.det_at]
  congr 1
  ext i j
  rcases i with ⟨i|i⟩ <;> rcases j with ⟨j|j⟩ <;>
    simp [form,border,pivot,delta,mul_diagonal,step,one_apply,Fin.eq_zero]

end Test
end Rank2.Merge
