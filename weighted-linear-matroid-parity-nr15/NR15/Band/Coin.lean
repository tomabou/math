import NR15.Band.Base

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


def value (h : ℕ) (τ : ℝ) := ((2*h+5:ℕ):ℝ) * (1000000000000 * ((2*h+5:ℕ):ℝ) * τ)
theorem value_eq :
    value h τ = (Horizon.rounds (plan N R G h)+1:ℝ) * cash (plan N R G h) τ := by
  unfold value Horizon.rounds cash
  change (↑(2*h+5:ℕ):ℝ) * _ = ((↑(2*h+4:ℕ):ℝ)+1) * _
  rw [← Nat.cast_add_one];rfl

theorem cash_value (u : 1 ≤ τ) :
    cash (plan N R G h) τ ≤ value h τ := by
  rw [value_eq (N:=N) (R:=R) (G:=G)]
  exact le_mul_of_one_le_left (Horizon.cash_nonneg _ u)
    (le_add_of_nonneg_left (by positivity))

theorem value_pos (u : 1 ≤ τ) (h : ℕ) : 1 ≤ value h τ :=
  (Horizon.cash_one (plan 1 1 1 h) u).trans (cash_value u)

theorem value_wide (u : 1 ≤ τ) (h : ℕ) : 1000000000000*τ ≤ value h τ :=
  (Horizon.cash_le (plan 1 1 1 h) u).trans (cash_value u)

theorem value_upper (u : 1 ≤ τ) (h : ℕ) :
    value h τ ≤ 25000000000000 * (h+1:ℝ)^2 * τ := by
  unfold value;push_cast
  have w := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(h:ℝ)+5)
    (show 2*(h:ℝ)+5 ≤ 5*(h+1:ℝ) by linarith [(Nat.cast_nonneg (α:=ℝ) h)]) 2
  linarith only [mul_le_mul_of_nonneg_right w (zero_le_one.trans u)]

namespace Setup
variable (e : Setup N R G h z η δ)
include e

theorem stamp (m : ℕ) :
    pledge (plan N R G h) (rate R h δ η) m ≤ (m:ℝ)*value h (rate R h δ η) :=
  mul_le_mul_of_nonneg_left (cash_value e.one) (by positivity)

theorem coins (m : ℕ) : (m:ℝ) ≤ (m:ℝ) * value h (rate R h δ η) :=
  le_mul_of_one_le_right (by positivity) (value_pos e.one h)

theorem extra : (Track.overhead (plan N R G h):ℝ) + 1 ≤
    8*base N R G * value h (rate R h δ η) := by
  have a : Track.overhead (plan N R G h) + 1 ≤ 8*base N R G := by
    have := e.n_le;have := e.positive;have := e.overhead;omega
  have b := (Nat.cast_le (α:=ℝ)).mpr a
  push_cast at b
  linarith only [b,e.coins (base N R G)]

theorem service :
    Track.service (kit N R G h) (rate R h δ η) ≤
      1010 * base N R G * value h (rate R h δ η) := by
  have x := e.stamp (Track.regular (kit N R G h))
  have y := (Nat.cast_le (α:=ℝ)).mpr e.regular
  have q := mul_le_mul_of_nonneg_right y (zero_le_one.trans (value_pos e.one h))
  have a : N + Census.segments (plan N R G h) + 1 ≤ 10*base N R G := by
    rw [segments_eq];have := e.n_le;have := e.l_le;have := e.positive;omega
  have b := (Nat.cast_le (α:=ℝ)).mpr a
  push_cast at b q
  change (N:ℝ) + pledge (plan N R G h) _ _ + Census.segments (plan N R G h) + 1 ≤ _
  linarith only [b,x,q,e.coins (base N R G)]

end Setup

end NR15.Band
