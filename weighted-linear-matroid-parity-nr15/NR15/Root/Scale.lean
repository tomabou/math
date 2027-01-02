import NR15.Root.WE6
import NR15.Root.Long

/-! All branching conditions in the short regime as comparisons on
runtime integers. Logarithms and real powers are used only in proofs. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open NR53 Real
variable {R G W n : ℕ} {x y : ℝ}

def level (R n : ℕ) := Real.log (n:ℝ) / Real.log (R:ℝ)
def width (R W : ℕ) := max (1/2) (level R W)

theorem radix (hr : 1 < R) : (1:ℝ) < R := by exact_mod_cast hr

theorem pow_level (hr : 1 < R) (hn : 0 < n) : (R:ℝ)^(level R n) = n := by
  have ri := radix hr
  have pr : (0:ℝ) < R := by linarith
  rw [level,rpow_def_of_pos pr,mul_div_cancel₀ _ (log_pos ri).ne',exp_log (by positivity)]

theorem pow_width (hr : 1 < R) (hw : 0 < W) :
    (R:ℝ)^(width R W) = max (√(R:ℝ)) (W:ℝ) := by
  rw [width,(strictMono_rpow_of_base_gt_one (radix hr)).monotone.map_max,
    pow_level hr hw,sqrt_eq_rpow]

theorem width_fit (hr : 1 < R) (hw : 0 < W) : (W:ℝ) ≤ (R:ℝ)^(width R W) := by
  rw [pow_width hr hw]; exact le_max_right _ _

theorem level_pos (hr : 1 < R) (hn : 0 < n) : 0 ≤ level R n := by
  rw [← rpow_le_rpow_left_iff (radix hr),pow_level hr hn,rpow_zero]
  exact_mod_cast hn

theorem width_le (hr : 1 < R) (hw : 0 < W) (small : W ≤ R) : width R W ≤ 1 := by
  rw [width,max_le_iff]
  refine ⟨by norm_num,?_⟩
  rw [← rpow_le_rpow_left_iff (radix hr),pow_level hr hw,rpow_one]
  exact_mod_cast small

theorem level_cap {d : ℕ} (hr : 1 < R) (hn : 0 < n) (pos : 0 < d)
    (l : n^d ≤ R) : level R n ≤ 1/(d:ℝ) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ)<d),← rpow_le_rpow_left_iff (radix hr),
    rpow_one,rpow_mul_natCast (by positivity),pow_level hr hn]
  exact_mod_cast l

theorem cross (hr : 1 < R) (hg : 0 < G) (hw : 0 < W) :
    W^6 ≤ R^3*G^8 ↔ width R W ≤ 1/2+4*level R G/3 := by
  have a := level_pos hr hg
  have ri := radix hr
  have pr : (0:ℝ) < R := by linarith
  rw [width,max_le_iff,and_iff_right (by linarith)]
  have t : (6:ℝ)*level R W ≤ 3+level R G*8 ↔ W^6 ≤ R^3*G^8 := by
    rw [← rpow_le_rpow_left_iff ri,mul_comm,rpow_add pr]
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,
      show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      rpow_mul_natCast pr.le,rpow_mul_natCast pr.le,pow_level hr hg,pow_level hr hw,
      rpow_natCast]
    norm_cast
  rw [← t]
  constructor <;> intro <;> linarith

theorem on_light (hr : 1 < R) (hg : 0 < G) (hw : 0 < W)
    (a : G^8 ≤ R) (b : W^6 ≤ R^3*G^8) :
    Chart (level R G) (width R W) (price (level R G) (width R W)) :=
  light (level_pos hr hg) (by exact_mod_cast level_cap hr hg (by decide : 0 < 8) a)
    (le_max_left ..) ((cross hr hg hw).mp b)

theorem on_medium (hr : 1 < R) (hg : 0 < G) (a : G^5 ≤ R) :
    Chart (level R G) (1/2) (2+level R G/2) :=
  medium (level_pos hr hg) (by exact_mod_cast level_cap hr hg (by decide : 0 < 5) a)

theorem pow_price (hr : 1 < R) (hg : 0 < G) (hw : 0 < W) :
    (R:ℝ)^(price (level R G) (width R W)) ≤
      (R:ℝ)^2*√(G:ℝ) + (R:ℝ)*√(R:ℝ)*W := by
  have ri := radix hr
  have pr : (0:ℝ) < R := by linarith
  have g : (R:ℝ)^(level R G/2) = √(G:ℝ) := by
    rw [div_eq_mul_one_div,rpow_mul pr.le,pow_level hr hg,sqrt_eq_rpow]
  have m : (R:ℝ)^((3:ℝ)/2) = (R:ℝ)*√(R:ℝ) := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add pr,rpow_one,sqrt_eq_rpow]
  rw [price,(strictMono_rpow_of_base_gt_one ri).monotone.map_max,max_le_iff,
    rpow_add pr,g,rpow_add pr,m,pow_width hr hw,Real.rpow_two]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [mul_max_of_nonneg _ _ (by positivity),max_le_iff]
  refine ⟨?_,le_add_of_nonneg_left (by positivity)⟩
  rw [mul_assoc,Real.mul_self_sqrt pr.le,←sq]
  exact (le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.mpr (by exact_mod_cast hg))).trans (le_add_of_nonneg_right (by positivity))

end NR15.Root.Short
