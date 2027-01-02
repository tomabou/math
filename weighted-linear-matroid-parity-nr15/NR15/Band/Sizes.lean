import NR15.Band.Setup

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}

open Short (Sizes level)
variable {h₀ : Case R G z η}

namespace Case
variable (e : Case R G z η)
include e
theorem rpos : (0:ℝ) < R := by have := e.pos;positivity

theorem diag : Sizes R (1-exponent R G) (tile R G) :=
  Short.sizes e.pos e.setup e.plot.split (by linarith [e.plot.bounds.2.1]) e.bounds.1
    (e.bounds.2.trans (by gcongr; norm_num))

theorem left : Sizes R (1-level R G) (piece R G) :=
  Short.sizes e.pos e.rounds e.plot.ge e.plot.bounds.1
    (Short.pow_level e.pos e.rounds).le
    (by rw [Short.pow_level e.pos e.rounds];linarith)

theorem right : Sizes R (1-level R G-exponent R G) (block R G) := by
  rw [sub_sub]
  refine Short.sizes e.pos (Nat.mul_pos e.rounds e.setup) e.plot.bounds.2.2.2.1
    e.plot.bounds.2.2.2.2 ?_ ?_
  · rw [rpow_add e.rpos,Short.pow_level e.pos e.rounds,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left e.bounds.1 (by positivity)
  rw [rpow_add e.rpos,Short.pow_level e.pos e.rounds,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left e.bounds.2 (Nat.cast_nonneg G)).trans ?_
  rw [← mul_assoc,mul_comm (G:ℝ),mul_assoc]
  gcongr;norm_num

theorem narrow : Sizes R (1-level R G-2*exponent R G) (ordinary R G) := by
  rw [sub_sub]
  refine Short.sizes e.pos (Nat.mul_pos e.rounds (pow_pos e.setup 2))
    e.plot.bounds.2.2.1 e.plot.cap ?_ ?_
  · rw [rpow_add e.rpos,mul_comm (2:ℝ),rpow_mul e.rpos.le,rpow_two,
      Short.pow_level e.pos e.rounds]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e.bounds.1 2) (by positivity)
  rw [rpow_add e.rpos,mul_comm (2:ℝ),rpow_mul e.rpos.le,rpow_two,
    Short.pow_level e.pos e.rounds]
  push_cast
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e.bounds.2 2)
    (Nat.cast_nonneg (α:=ℝ) G)).trans_eq (by ring)

theorem capped (d : Sizes R x n) : n ≤ R := by
  have h := d.fits.trans (rpow_le_rpow_of_exponent_le (Short.radix e.pos).le d.range.2)
  rw [rpow_one] at h;exact_mod_cast h

theorem half : √(R:ℝ) ≤ (tile R G:ℝ)*32 := by
  rw [Real.sqrt_eq_rpow,mul_comm]
  exact (rpow_le_rpow_of_exponent_le (Short.radix e.pos).le
    (show (1:ℝ)/2 ≤ 1-exponent R G by linarith [e.plot.bounds.2.1])).trans e.diag.covers

theorem many : 2 ≤ tile R G ∧ 2*R ≤ tile R G ^ 5 := by
  have h : R ≤ (tile R G*32)^2 := by
    exact_mod_cast ((Real.sqrt_le_iff.mp e.half).2)
  have z₀ := e.large
  have t : 32 ≤ tile R G := by
    by_contra! h₁
    have h₂ := Nat.pow_le_pow_left (Nat.mul_le_mul_right 32 (show tile R G ≤ 31 by omega)) 2
    omega
  refine ⟨by omega,(Nat.mul_le_mul_left 2 h).trans ?_⟩
  rw [show (5:ℕ) = 2+3 from rfl,pow_add,mul_pow,mul_left_comm]
  exact Nat.mul_le_mul_left _ (le_trans (show 2*32^2 ≤ (32:ℕ)^3 by decide) (Nat.pow_le_pow_left t _))

end Case


end NR15.Band
