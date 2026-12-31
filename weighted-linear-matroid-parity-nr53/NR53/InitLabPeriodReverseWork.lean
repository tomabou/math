import NR53.InitLabPeriodReverseInvoice
import NR53.WideLabOrdinaryFee
import NR53.WideLabSurveyAllowed

/-! All extra scans and the lower log have the same rectangular charge. The existing matrix routine is selected by the finite support diagnostics. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

def base (u N : ℕ) : ℝ := (u:ℝ)^12 * N * (logFactor (200*N):ℝ)^2

def cost (δ : ℝ) (u rank N : ℕ) (short : Bool) : ℝ :=
  max (base u N)
    (if short then Wave.ordinaryFee δ u N else Wave.allowance δ rank N)

def allocation (δ : ℝ) (u rank N : ℕ) (short : Bool) : ℝ :=
  100000 * cost δ u rank N short

theorem base_width (N : ℕ) (p : 1 ≤ u) : (N:ℝ) ≤ base u N :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) (show 1 ≤ (u:ℝ)^12 from one_le_pow₀
    (Nat.one_le_cast.mpr p))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))))

theorem allocation_base (δ : ℝ) (u rank N : ℕ) (s : Bool) :
    100000 * base u N ≤ allocation δ u rank N s :=
  mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

theorem allocation_scale (δ : ℝ) (u rank N : ℕ) (s : Bool) :
    cost δ u rank N s ≤ allocation δ u rank N s :=
  le_mul_of_one_le_left ((show 0 ≤ base u N by unfold base;positivity).trans
    (le_max_left _ _)) (by norm_num)

theorem allocation_width (δ : ℝ) (rank N : ℕ) (s : Bool) (p : 1 ≤ u) :
    (N:ℝ) ≤ allocation δ u rank N s :=
  (base_width N p).trans ((le_max_left _ _).trans (allocation_scale ..))

end Reversal
end Bound

end NR53.Branched.Rescan.Period
