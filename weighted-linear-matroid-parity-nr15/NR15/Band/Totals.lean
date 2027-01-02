import NR15.Band.Quota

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


theorem supplement (k W j : ℕ) (p : i ≤ k*need R G j) :
    2*i*marginal N R G h δ ≤
    2000000000 * ((k:ℝ)+1)*extraRate N R h δ*weight R G W j := by
  have a := e.fx
  have b : (1:ℝ) ≤ ((h:ℝ)+1)^2 :=
    one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  unfold marginal extraRate weight
  split
  · rw [mul_zero];positivity
  next u =>
    rw [need,ite_eq_right u] at p
    have v : (i:ℝ) ≤ ((k:ℝ)+1)*j := by
      exact_mod_cast p.trans (Nat.mul_le_mul_right j (Nat.le_succ _))
    have w : √(R:ℝ)*j ≤ (R:ℝ)*√(G:ℝ) + √(R:ℝ)*((W:ℝ)+j) := by
      linarith only [show 0 ≤ (R:ℝ)*√(G:ℝ) by positivity,show 0 ≤ √(R:ℝ)*W by positivity]
    have q := mul_le_mul (show (1:ℝ)*√(R:ℝ)*j ≤ _ by simpa using w)
      (show (1:ℝ) ≤ _ from b) zero_le_one (by positivity)
    have b₁ := mul_le_mul_of_nonneg_right v
      (show 0 ≤ (N:ℝ)*√(R:ℝ)*factor R h δ by positivity)
    unfold pivot
    linarith only [b₁,mul_le_mul_of_nonneg_left q
      (show 0 ≤ ((k:ℝ)+1)*N*factor R h δ by positivity)]

theorem firm (k j W : ℕ) (v : G^5 < R → j = 0) (q : allowance R G W η) :
    18000 * ((k:ℝ)+1)*N*(R+j:ℝ) * value h (rate R h δ η) ≤
    2000000000000000000000 * ((k:ℝ)+1)*extraRate N R h δ*weight R G W j := by
  have p := e.fx
  have b := mul_le_mul_of_nonneg_left (value_upper e.one h)
    (show 0 ≤ 18000 * ((k:ℝ)+1)*N*(R+j:ℝ) by positivity)
  have w := mul_le_mul_of_nonneg_left (e.supply v q)
    (show 0 ≤ ((k:ℝ)+1)*extraRate N R h δ by unfold extraRate;positivity)
  have y : 0 ≤ ((k:ℝ)+1)*extraRate N R h δ*weight R G W j := by
    unfold weight extraRate;positivity
  unfold rate at b ⊢
  unfold extraRate at w y ⊢
  linarith only [b,w,y]

theorem total {t : ℕ} (s₀ : t ≤ k*G) (s₁ : n ≤ k*N*(R+j)) (s₂ : i ≤ k*need R G j)
    (v : G^5 < R → j = 0) (q : allowance R G W η) :
    50 * N * R * value h (rate R h δ η) + budget N R G h δ η t n i ≤
      totalPrice N R G h δ k W j := by
  have p := e.fx
  have b := (mul_le_mul_of_nonneg_right (e.batch s₀ s₁ s₂) e.val).trans (e.firm k j W v q)
  have y : 0 ≤ ((k:ℝ)+1)*extraRate N R h δ*weight R G W j := by
    unfold weight extraRate;positivity
  unfold totalPrice budget
  linarith only [b,y,e.supplement k W j s₂]

end Setup
end NR15.Band
