import Rank2.UniformResult.Strict

/-! The dimension term fits the target in the variable count even
in some unbalanced shapes. The cutoff is the ratio of the two
leading exponents. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Complete
open UniformResult
variable {ε H : ℝ} {n p m : ℕ} {full : Bool}

def ratio (full : Bool) : ℝ := if full then 14/9 else 599/450

theorem linear_fits (hH : 0 < H) (h : (extent n p m:ℝ) ≤ H * width m) :
    (extent n p m:ℝ) ≤ H * (width m:ℝ)^(ratio full) := by
  exact h.trans (mul_le_mul_of_nonneg_left (by
    simpa only [Real.rpow_one] using Resize.width_power (s:=1)
      (t:=ratio full) (by unfold ratio;split <;> norm_num) m) hH.le)

theorem width_control (hε : 0 < ε) (hH : 0 < H)
    (h : (extent n p m:ℝ) ≤ H * (width m:ℝ)^(ratio full)) :
    cost (ε/2) full n p m ≤ (H^(9/4+ε/2)+1) * (width m:ℝ)^(Assembly.exponent full ε) := by
  have ha : ratio full * (9/4+ε/2) ≤ Assembly.exponent full ε := by
    cases full <;> norm_num [ratio,Assembly.exponent] <;> linarith
  have hb : Assembly.exponent full (ε/2) ≤ Assembly.exponent full ε := by
    unfold Assembly.exponent;linarith
  have hz : (0:ℝ) ≤ width m := by positivity
  rw [cost,add_mul,one_mul]
  refine add_le_add ?_ (Resize.width_power hb _)
  have hu := Real.rpow_le_rpow (by positivity) h (by linarith : (0:ℝ) ≤ 9/4+ε/2)
  rw [Real.mul_rpow hH.le (by positivity),← Real.rpow_mul hz] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (Resize.width_power ha _) (by positivity))

end Rank2.Complete
