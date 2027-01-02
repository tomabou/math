import NR15.Compact.Fits

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}


namespace Closed
variable (y : Closed d x)
include y

theorem step_eq (z : Regular x) (h : k ≤ len x) (e : i < count d) (j : ℕ) :
    step (trim d x) k i j = step x k (row d i) j := by
  induction k generalizing i with
  | zero => exact congrFun (in_old _ e) j
  | succ k ih =>
    change step (trim d x) k i j + coef (trim d x) i k *
      step (trim d x) k (tip (trim d x) k) j =
      step x k (row d i) j + coef x (row d i) k * step x k (tip x k) j
    rw [in_coef _ e,ih (by omega) e]
    by_cases v : coef x (row d i) k = 0
    · rw [v,zero_mul,zero_mul]
    obtain ⟨t,l⟩ := y.atTip z h (y.live _ h _ (y.valid _ e).1 v).2
    rw [ih (by omega) t,l]

theorem result (s : Fits x N c D) (w : i < size x) (l : j < cols x) :
    output d x i j = applied x i j := by
  rw [output,merge,tab_in _ _ w,apply_spec s w l]
  by_cases v : mask d i
  · obtain ⟨a,o⟩ := y.right _ w v
    rw [ite_eq_left v,apply_spec (y.fits s) a l]
    change step (trim d x) (len x) (whereIs d i) j = _
    rw [y.step_eq s.toRegular le_rfl a,o]
  rw [ite_eq_right v,y.held w v le_rfl]
end Closed


end NR15.Compact
