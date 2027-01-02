import NR15.Tier.TzLedger
import NR53.FirstScale
import NR53.Charge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Front Phys Classical Finset
open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {F : Type} [Field F] [DecidableEq F] {n a b : ℕ}
  {ι : Type*} {time : ι → ℝ} {n₀ a₀ b₀ : ι → ℕ}
set_option maxHeartbeats 1200000


theorem hours_limit (a e : ℕ) :
    hours a e ≤ 250000*(a+1)*(min e (2*a+2)+1) := by
  unfold hours
  rw [← Int.ofNat_le]
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem hours_le (a e : ℕ) : hours a e ≤ 250000*(a+1)*(e+1) :=
  (hours_limit ..).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left _ _) _))

theorem hours_sq (a e : ℕ) : 2*hours a e ≤ 1500000*(a+1)^2 := by
  refine (Nat.mul_le_mul_left _ ((hours_limit a e).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_right _ _) _)))).trans ?_
  rw [← Int.ofNat_le]
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem hours_log {e m : ℕ} (p : 0 < n) (s : a ≤ n) (u : m ≤ 2*hours a e) :
    logFactor m ≤ 12004 * logFactor n := by
  have w : a+1 ≤ 2*n := by omega
  have u' := u.trans ((hours_sq a e).trans (Nat.mul_le_mul_left 1500000 (Nat.pow_le_pow_left w 2)))
  have b : m+2 ≤ (3000*n+2)^2 := by nlinarith
  have q := Launch.log_square b
  have t := logFactor_scale (n:=n) (k:=3000) (m:=3000*n) le_rfl
  omega

end NR15.Small.Screen.Dual.Forecast.Sprint
