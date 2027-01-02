import NR15.Band.Shifts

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


theorem delta (u : R ≤ G^5) : (splits R G:ℝ) * rebuild R h δ ≤ value h (rate R h δ η) := by
  have x : exponent R G ≤ η := by
    rw [exponent,ite_eq_right u.not_gt,(e.late u).2,ell]
    split <;> linarith
  have q := (e.bounds.2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Short.radix e.pos).le x) (by norm_num)))
  have w := mul_le_mul_of_nonneg_right q (zero_le_one.trans e.fx)
  have t := value_wide e.one h
  have p := e.fx
  unfold rate at t ⊢
  unfold rebuild
  linarith only [w,t,show 0 ≤ (R:ℝ)^η * factor R h δ by positivity]

theorem space (u : R ≤ G^5) (m : ℕ) :
    Rebase.roomCost (plan N R G h) m (rebuild R h δ) ≤
      m*value h (rate R h δ η) := by
  change (splits R G:ℝ) * m * rebuild R h δ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (e.delta u) (Nat.cast_nonneg (α:=ℝ) m)]

theorem ship (u : R ≤ G^5) (f : Fits R z D) (f' : Fits R z D') (i : ℕ) :
    (Rebase.delivery (plan N R G h) D D' i:ℝ) ≤
      6 * base N R G * value h (rate R h δ η) + i * pivot N R h δ := by
  have g (E : Port.Factors F) (p : Fits R z E) : (width E:ℝ) ≤ √(R:ℝ) := by
    rw [sqrt_eq_rpow,← (e.late u).1]
    exact p
  have b : (1:ℝ) ≤ √(R:ℝ) := by
    rw [sqrt_eq_rpow]
    exact one_le_rpow (Short.radix e.pos).le (by norm_num)
  have y : (width D:ℝ)+width D'+4 ≤ 6*√(R:ℝ) := by linarith only [b,g D f,g D' f']
  have a : (1:ℝ) ≤ N := by exact_mod_cast e.positive
  have x := mul_le_mul (show (N:ℝ)+1 ≤ 2*N by linarith only [a]) y (by positivity) (by positivity)
  have w := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) i)
  have q := le_mul_of_one_le_right (show 0 ≤ (i:ℝ)*N*√(R:ℝ) by positivity) e.fx
  have m := (Nat.cast_le (α:=ℝ)).mpr e.n_le
  change (↑(N+2+(2*N+i*((N+1)*(width D+width D'+4)))+1:ℕ):ℝ) ≤ _
  push_cast
  unfold pivot
  linarith only [m,a,w,q,e.coins (base N R G),show 0 ≤ (i:ℝ)*N*√(R:ℝ) by positivity]

theorem piv (N' : ℕ) : 0 ≤ pivot N' R h δ := by
  have q := e.fx
  unfold pivot
  positivity

end Setup
end NR15.Band
