import NR15.Band.Overall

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

theorem first_piece (a₀ : L*m ≤ R) (t : G ≤ L^2) :
    (G:ℝ)*L*(m:ℝ)^2 ≤ (R:ℝ)^2*√(G:ℝ) := by
  have h : √(G:ℝ) ≤ L := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast t⟩
  have y : (L:ℝ)*m ≤ R := by exact_mod_cast a₀
  calc
    _ = √(G:ℝ) * (√(G:ℝ)*m) * ((L:ℝ)*m) := by
      rw [←mul_assoc (√(G:ℝ)) (√(G:ℝ)),mul_self_sqrt (by positivity)];ring
    _ ≤ √(G:ℝ) * R * R := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h (by positivity)).trans y) (by positivity)) y
        (by positivity) (by positivity)
    _ = _ := by ring

theorem second_piece (a₀ : L*m ≤ R) (l₀ : 0 < L)
    (t : R ≤ L^4*G) (f : roof G < n) :
    (m:ℝ)^2 ≤ R*√(R:ℝ)*n := by
  have y : (L:ℝ)*m ≤ R := by exact_mod_cast a₀
  have z₁ : G ≤ n^2 := (roof_sq _).trans (by rw [sq];exact Nat.mul_self_le_mul_self f.le)
  have z₂ : R ≤ (L^2*n)^2 := t.trans ((Nat.mul_le_mul_left (L^4) z₁).trans_eq (by ring))
  have u : √(R:ℝ) ≤ (L:ℝ)^2*n := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast z₂⟩
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)^2 by positivity)
  calc
    _ = ((L:ℝ)*m)^2 := (mul_pow ..).symm
    _ ≤ (R:ℝ)^2 := pow_le_pow_left₀ (by positivity) y _
    _ = R*√(R:ℝ)*√(R:ℝ) := by rw [mul_assoc,mul_self_sqrt (by positivity),sq]
    _ ≤ R*√(R:ℝ)*((L:ℝ)^2*n) := by gcongr
    _ = _ := by ring

theorem vertical (e : Setup N R G h z η δ) (f : R ≤ G^5) (b : roof G < n) :
    65536*N*((tile R G:ℝ)^2*factor R h δ) ≤
      R*fee N R G h δ η + R*(n:ℝ)*(pivot N R h δ)/2 := by
  have x₁ := e.fx
  have x₂ := e.floor
  have h₁ : 0 ≤ pivot N R h δ := by unfold pivot;positivity
  have g : splits R G = major R G := ite_eq_right f.not_gt
  have y : G ≤ (splits R G)^2 ∨ R ≤ (splits R G)^4*G := by rw [g];exact regime R G
  rcases y with v|v
  · refine (e.price_diag ?_).trans (le_add_of_nonneg_right (by positivity))
    have d := first_piece e.area v
    have a₁ : (R:ℝ)^η = √(G:ℝ) := by
      rw [(e.late f).2,div_eq_mul_one_div,rpow_mul e.rpos.le,Short.pow_level e.pos e.rounds,
        ← sqrt_eq_rpow]
    rw [a₁]
    linarith only [mul_le_mul_of_nonneg_right d (zero_le_one.trans x₁),
      show 0 ≤ (R:ℝ)^2*√(G:ℝ)*factor R h δ by positivity]
  have a₁ := second_piece e.area e.setup v b
  refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (show 0 ≤ fee N R G h δ η by linarith)))
  unfold pivot
  linarith only [mul_le_mul_of_nonneg_right a₁
    (show 0 ≤ (N:ℝ)*factor R h δ by positivity),
    show 0 ≤ (N:ℝ)*R*√(R:ℝ)*n*factor R h δ by positivity]


end NR15.Band
