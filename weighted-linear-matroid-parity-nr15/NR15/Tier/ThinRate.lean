import NR15.Matrix.Tiles
import NR15.Root.Scale
/-! Rectangular action of a weighted basis. The smaller of the
two tile sides may be a constant multiple of the threshold. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Thin
open NR53 Real NR15.Root.Bands NR15.Root.Short
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R H D n : ℕ} {θ δ q : ℝ}


def rate (R : ℕ) (θ δ : ℝ) : ℝ :=
  34 * (R:ℝ)^(θ^2/4+δ) * logFactor R

def unit (R H : ℕ) (θ δ : ℝ) := (R:ℝ)*H*rate R θ δ
def fee (R H D n : ℕ) (θ δ : ℝ) := ((D:ℝ)+R)*(n+H)*rate R θ δ

structure Fits (R H : ℕ) (θ : ℝ) : Prop where
  scale : 1 < R
  pos : 0 < H
  short : H ≤ R
  exponent : 0 ≤ θ
  bound : (H:ℝ) ≤ 34*(R:ℝ)^θ

theorem exponent (u : 0 ≤ q) (v : q ≤ 1) :
    U q 1 q ≤ 1 + q + q^2/4 := by
  rw [U,ite_eq_left (le_min le_rfl v),benchmark,max_eq_left (by nlinarith)]
  rcases u.eq_or_lt with w|w
  · subst q
    norm_num
  exact le_of_eq (by field_simp;ring)

namespace Fits
variable (a : Fits R H θ)
include a

theorem angle : level R H ≤ 1 :=
  (le_max_right _ _).trans (width_le a.scale a.pos a.short)

theorem charge :
    (R:ℝ)^(level R H ^ 2 / 4) ≤ 34 * (R:ℝ)^(θ^2/4) := by
  have r := radix a.scale
  have y : (0:ℝ) < R := by linarith
  by_cases h : level R H ≤ θ
  · exact (rpow_le_rpow_of_exponent_le r.le
      (show level R H ^ 2 / 4 ≤ θ^2/4 by
        have := level_pos a.scale a.pos;gcongr)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have v : level R H ^ 2 / 4 ≤ θ^2/4 + (level R H - θ) := by
    have := a.angle
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
      (show 0 ≤ 4-level R H-θ by linarith)]
  have e : (R:ℝ)^(level R H - θ) ≤ 34 := by
    rw [rpow_sub y,pow_level a.scale a.pos,div_le_iff₀ (by positivity)]
    exact a.bound
  apply le_trans (rpow_le_rpow_of_exponent_le r.le v)
  rw [rpow_add y,mul_comm]
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem tile :
    (R:ℝ)^(U (level R H) 1 (level R H)+δ) ≤ unit R H θ δ := by
  have r := radix a.scale
  have y : (0:ℝ) < R := by linarith
  have v := add_le_add_left (Thin.exponent (level_pos a.scale a.pos) a.angle) δ
  apply le_trans (rpow_le_rpow_of_exponent_le r.le v)
  rw [rpow_add y,rpow_add y,rpow_add y,rpow_one,pow_level a.scale a.pos]
  have t := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a.charge (show 0 ≤ (R:ℝ)*H by positivity))
    (show 0 ≤ (R:ℝ)^δ by positivity)
  refine t.trans ?_
  unfold unit rate
  rw [rpow_add y,← mul_assoc,← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (show (1:ℝ) ≤ logFactor R by exact_mod_cast logFactor_pos _))
  exact le_of_eq (by ring)

variable (p : 0 < δ)
include p

theorem log_rate : (logFactor R:ℝ) ≤ rate R θ δ := by
  have := one_le_rpow (radix a.scale).le (show 0 ≤ θ^2/4+δ by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith)

theorem log_unit : (logFactor R:ℝ) ≤ unit R H θ δ := by
  have v : (1:ℝ) ≤ R*H := by exact_mod_cast Nat.mul_pos (Nat.zero_lt_of_lt a.scale) a.pos
  exact (a.log_rate p).trans (le_mul_of_one_le_left (by unfold rate;positivity) v)

theorem total :
    (count D R:ℝ) * (count n H * unit R H θ δ) ≤ fee R H D n θ δ := by
  have m (b c : ℕ) : (count b c:ℝ)*c ≤ b + (c:ℝ) := by
    exact_mod_cast (show count b c*c ≤ b+c by
      rw [count,Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self b c) _)
  unfold unit fee
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul (m D R) (m n H) (by positivity) (by positivity)) (by unfold rate;positivity))
  exact le_of_eq (by ring)

end Fits
end NR15.Tier.Thin

