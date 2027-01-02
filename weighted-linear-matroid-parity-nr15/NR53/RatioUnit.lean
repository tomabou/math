import NR53.RatioPanel

/-! Monotonicity after division by the number of rows, without dividing at zero. This lets disjoint pieces share a larger product bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.WideChoice
open Finset Elim Oblong
variable {F : Type} [Field F] [DecidableEq F] {s δ : ℝ} {I : Type*}
  {n m k t w r : ℕ} {T : I → ℝ}

def unit (s : ℝ) (n t : ℕ) :=
  min ((n:ℝ)^(s-2)*t) ((n:ℝ)^(slope s-2)*span n t)

theorem unit_nonneg (s : ℝ) (n t : ℕ) : 0 ≤ unit s n t := by unfold unit; positivity

theorem times_unit (h : 2 ≤ s) (n t : ℕ) : (n:ℝ)*unit s n t = tariff s n t := by
  have u (v : ℝ) (p : 2 ≤ v) (w : ℕ) :
      (n:ℝ)*((n:ℝ)^(v-2)*w) = wideTime v n w := by
    unfold wideTime
    rw [show v-1 = 1+(v-2) by ring,Real.rpow_add_of_nonneg (by positivity)
      (by norm_num) (by linarith),Real.rpow_one,mul_assoc]
  unfold unit tariff price
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (n:ℝ)),u s h,u _ (slope_ge h)]

theorem unit_mono_both (h : 2 ≤ s) (a : n ≤ m) (b : t ≤ w) :
    unit s n t ≤ unit s m w := by
  have e := slope_ge h
  unfold unit
  refine min_le_min ?_ ?_
  · gcongr
  · exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr a) (by linarith))
      (Nat.cast_le.mpr (span_mono a b)) (by positivity) (by positivity)

theorem per_row (h : 2 ≤ s) (a : n ≤ m) (b : t ≤ w) :
    tariff s n t ≤ (n:ℝ)*unit s m w :=
  (times_unit h _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left (unit_mono_both h a b) (by positivity))

/-! Distribute a common charge over the actual row populations. The factor is defined by the large dimensions only. -/
def share (s : ℝ) (m w : ℕ) := unit s (8*m) (8*w) / w

theorem share_one (h : 2 ≤ s) (p : 0 < m) (q : 0 < w) : 1 ≤ share s m w := by
  rw [share,le_div_iff₀ (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (↑(8*m:ℕ):ℝ))
  rw [times_unit h]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : w ≤ 8*w))
    (by positivity)).trans (cover (by omega) h)

theorem allowance (h : 2 ≤ s) (q : 0 < w)
    (u : n ≤ 8*m) (v : t ≤ 8*w) (a : n ≤ 8*k) :
    tariff s n t ≤ 8 * (share s m w * (k:ℝ)*w) := by
  apply (per_row h u v).trans
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (unit_nonneg ..)).trans_eq ?_
  unfold share
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_right_comm (_ / (w:ℝ)) (k:ℝ),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.ne')]
  ring

theorem share_total (h : 2 ≤ s) (m w : ℕ) :
    share s m w * ((m:ℝ)*w) ≤ ((8:ℝ)^(s+1))*tariff s m w := by
  refine le_trans ?_ (show tariff s (8*m) (8*w) ≤ _ from by
    simpa only [Nat.cast_ofNat] using grow (by decide : 0 < 8) (le_refl (8*m)) (le_refl (8*w)) h)
  by_cases p : w = 0
  · rw [p,Nat.cast_zero,mul_zero,mul_zero]; exact nonneg ..
  rw [share,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p),
    mul_comm,← times_unit h]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : m ≤ 8*m)) (unit_nonneg ..)

end NR53.WideChoice
