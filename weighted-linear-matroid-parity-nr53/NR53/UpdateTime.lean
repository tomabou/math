import NR53.Narrow

/-! The smaller square and wide products in a chart update fit in the cost
of the final thin product. This also accounts for extracting all entries. -/
set_option autoImplicit false
namespace NR53
open Elim
variable {m n b : ℕ} {s : ℝ}

theorem narrow_cover (hm : 0 < m) (hs : 2 ≤ s) :
    (m:ℝ)*n ≤ narrowTime s m b n :=
  (wide_cover hm hs).trans
    (le_mul_of_one_le_left (by unfold wideTime; positivity)
      (le_add_of_nonneg_right (by positivity)))

theorem wide_le_narrow (hb : 0 < b) (hbm : b ≤ m) (hs : 2 ≤ s) :
    wideTime (s+1/4) b n ≤ narrowTime s m b n := by
  have bm : (b:ℝ) ≤ m := by exact_mod_cast hbm
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have mp : (0:ℝ) < m := bp.trans_le bm
  have mm : (1:ℝ) ≤ m := by exact_mod_cast hb.trans_le hbm
  have e : (b:ℝ)^(s+1/4-1) = b * (b:ℝ)^(s-7/4) := by
    rw [mul_comm,← Real.rpow_add_one bp.ne',show s-7/4+1=s+1/4-1 by ring]
  have eq : (b:ℝ)/Real.sqrt m * (m:ℝ)^(s-1) = b * (m:ℝ)^(s-3/2) := by
    rw [div_mul_eq_mul_div,mul_div_assoc,Real.sqrt_eq_rpow,
      ← Real.rpow_sub mp,show s-1-1/2=s-3/2 by ring]
  unfold wideTime narrowTime
  rw [wideTime,← mul_assoc,e]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [add_mul,eq]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ bp.le
  exact (Real.rpow_le_rpow bp.le bm (by linarith : 0 ≤ s-7/4)).trans
    (Real.rpow_le_rpow_of_exponent_le mm (by linarith))

theorem pow_le_wide (hb : 0 < b) (hn : b ≤ n) (s : ℝ) :
    (b:ℝ)^s ≤ wideTime s b n := by
  have hv : (b:ℝ) ≠ 0 := by positivity
  unfold wideTime
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))
  rw [← Real.rpow_add_one hv,sub_add_cancel]

end NR53
