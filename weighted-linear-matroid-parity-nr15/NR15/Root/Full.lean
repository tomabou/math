import NR15.Root.Fee

/-! Once the first width crossing occurs, refresh the full
black-by-all rectangle. The same ticket as a factor update pays for
both parts, including the inverse. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open NR53 Real
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {R G W : ℕ} {q p ε : ℝ}

structure Full (R G W : ℕ) (q p : ℝ) : Prop where
  pos : 1 < R
  limit : 0 < G
  early : G^8 ≤ R
  fit : W ≤ R
  nonempty : 0 < W
  crossed : R^3*G^8 ≤ W^6
  dim : width R W = q
  endPrice : 3/2+q = p

namespace Full

theorem first (hr : 1 < R) (hg : 0 < G) (early : G^8 < R) (fit : W ≤ R)
    (e : ¬useLight R G W) :
    Full R G W (width R W) (price (level R G) (width R W)) := by
  have hit : R^3*G^8 < W^6 := by simpa [useLight,early] using e
  have nonempty : 0 < W := Nat.pos_of_ne_zero (by intro h; simp [h] at hit)
  have crossed := not_le.mp (mt (cross hr hg nonempty).mpr (not_le.mpr hit))
  refine ⟨hr,hg,early.le,fit,nonempty,hit.le,rfl,?_⟩
  rw [price,max_eq_right (by linarith [level_pos hr hg] :
    2+level R G/2 ≤ 3/2+width R W)]

variable (u : Full R G W q p)
include u

theorem crossed_exp : 1/2+4*level R G/3 ≤ q := by
  have h := u.pos
  have g := u.limit
  have w := u.nonempty
  have ri := radix h
  have pr : (0:ℝ) < R := by positivity
  rw [← u.dim]
  refine le_trans ?_ (le_max_right ..)
  have c : 3+level R G*8 ≤ level R W*6 := by
    rw [← Real.rpow_le_rpow_left_iff ri,rpow_add pr,
      show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_mul_natCast pr.le,rpow_mul_natCast pr.le,
      pow_level h g,pow_level h w,rpow_natCast]
    exact_mod_cast u.crossed
  linarith

theorem small : level R G ≤ 1/8 :=
  by exact_mod_cast level_cap u.pos u.limit (by decide : 0 < 8) u.early

theorem range : 0 ≤ q ∧ q ≤ 1 ∧ (W:ℝ) ≤ (R:ℝ)^q := by
  rw [← u.dim]
  exact ⟨le_trans (by norm_num) (le_max_left ..),
    width_le u.pos u.nonempty u.fit,width_fit u.pos u.nonempty⟩

theorem price_bound : U 1 1 q ≤ p - level R G := by
  rw [← u.endPrice]
  exact full (level_pos u.pos u.limit) u.small u.crossed_exp u.range.2.1

theorem factor_bound : U 1 q q ≤ p - level R G := by
  apply le_trans _ u.price_bound
  apply Rect.price_le zero_le_one u.range.1 u.range.1
  intro x y z hx hy hz
  refine le_trans ?_ (Rect.price_load zero_le_one zero_le_one u.range.1 hx hy hz)
  unfold OAI.LinearAlgebra.MatrixExponent.Rectangle.load
  nlinarith [mul_le_mul_of_nonneg_left u.range.2.1 hx,mul_le_mul_of_nonneg_left u.range.2.1 hz]

theorem scale (e : 0 < ε) (n : ℕ) :
    let t := single R (level R G) p ε
    (logFactor R:ℝ) ≤ t ∧ t ≤ fee .factor R G n R p ε ∧
    (R:ℝ)^(p-level R G+ε) ≤ t ∧ (W:ℝ)^(9/4+ε) ≤ t := by
  have a := u.range
  have b := radix u.pos
  have s := u.small
  have z := u.endPrice
  have c : (R:ℝ)^(p-level R G+ε) ≤ single R (level R G) p ε :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast logFactor_pos R)
  refine ⟨le_mul_of_one_le_right (by positivity) (Real.one_le_rpow b.le (by linarith)),
    le_mul_of_one_le_left (by unfold single; positivity)
      (by exact_mod_cast Bands.count_pos n R),c,?_⟩
  refine (rpow_le_rpow (by positivity) a.2.2 (by positivity :
    (0:ℝ) ≤ 9/4+ε)).trans ?_
  rw [← rpow_mul (by positivity)]
  exact (rpow_le_rpow_of_exponent_le b.le (by nlinarith)).trans c
end Full
end NR15.Root.Short
