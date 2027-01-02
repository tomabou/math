import NR15.Band.Coin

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
open WP
variable {D : Root.Port.Factors F}
open Root.Port (width)
open Gate

variable {s : Setup N R G h z η δ}
variable {D' : Root.Port.Factors F} {P : Finset ℕ}
open Horizon (cash pledge)

namespace Setup
variable (e : Setup N R G h z η δ)
include e


theorem shi (f : Fits R z D) :
    Horizon.shift (plan N R G h) D ≤
      2 * base N R G * cash (plan N R G h) (rate R h δ η) := by
  have b := rpow_le_rpow_of_exponent_le (Short.radix e.pos).le e.plot.product
  rw [rpow_add e.rpos,rpow_add e.rpos,rpow_one,Short.pow_level e.pos e.rounds] at b
  have w := (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) G)).trans b
  have a : (N:ℝ)*R ≤ 2*G*base N R G := by exact_mod_cast e.lower'
  have a₁ := mul_le_mul_of_nonneg_right a (show 0 ≤ (R:ℝ)^η by positivity)
  have c : (R:ℝ)^η ≤ cash (plan N R G h) (rate R h δ η) := by
    have r := le_mul_of_one_le_right (show 0 ≤ (R:ℝ)^η by positivity) e.fx
    have u := Horizon.cash_le (plan N R G h) e.one
    unfold rate at u ⊢
    linarith only [r,u,show 0 ≤ (R:ℝ)^η by positivity]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < G by exact_mod_cast e.rounds)
  change (G:ℝ)*((N:ℝ)*width D) ≤ _
  linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) N),a₁,
    mul_le_mul_of_nonneg_left c (show 0 ≤ (G:ℝ)*base N R G by positivity)]

theorem single (f : Fits R z D) (n : ℕ) :
    Horizon.single (plan N R G h) D n (rate R h δ η) ≤
      (22 * base N R G + 5 * (n:ℝ)) * cash (plan N R G h) (rate R h δ η) := by
  rw [Horizon.single,pledge,base_eq]
  push_cast
  linarith only [e.shi f]

theorem spent (f : Fits R z D) (P : Finset ℕ) (n : ℕ) :
    Horizon.spent (plan N R G h) D P (rate R h δ η) n (Horizon.rounds (plan N R G h)) ≤
      (23 * base N R G + 5 * (n:ℝ) + 5 * P.card * N) * value h (rate R h δ η) := by
  let u := plan N R G h
  have c := Horizon.cash_nonneg u e.one
  have a := mul_le_mul_of_nonneg_left (e.single f n) (Nat.cast_nonneg (α:=ℝ) (Horizon.rounds u))
  have b := e.stamp ((5*P.card+1)*N)
  have f₁ := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr e.n_le)
    (zero_le_one.trans (value_pos e.one h))
  rw [Horizon.spent]
  change _ + pledge u _ ((5*P.card+1)*N) ≤ _
  have g : (Horizon.rounds u:ℝ) * cash u (rate R h δ η) ≤ value h (rate R h δ η) := by
    rw [value_eq (N:=N) (R:=R) (G:=G)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) c
  push_cast at b
  dsimp only [u] at *
  linarith only [a,b,f₁,mul_le_mul_of_nonneg_left g
    (show 0 ≤ 22 * (base N R G:ℝ) + 5 * n by positivity)]

end Setup
end NR15.Band
