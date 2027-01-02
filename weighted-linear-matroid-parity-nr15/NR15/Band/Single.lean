import NR15.Band.Blocks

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

theorem direct_tile {b₀ : ℕ}
    (hr : 1 < R) (d : 0 < δ) (h : ℕ)
    (s₁ : Sizes R x b₀)
    (v : U x x z ≤ p) (w : 0 ≤ p)
    (u : 0 ≤ z ∧ z ≤ 1) (m₀ : (m:ℝ) ≤ (R:ℝ)^z) :
    Batch.Tile δ 5 (R,b₀,b₀,m) x x z ((R:ℝ)^p * factor R h δ) := by
  have e := (Short.radix hr).le
  have g : x ≤ (↑(5:ℕ):ℝ) := s₁.range.2.trans (by norm_num)
  refine ⟨Nat.zero_lt_of_lt hr,s₁.pos,s₁.pos,⟨s₁.range.1,g,s₁.fits⟩,
    ⟨s₁.range.1,g,s₁.fits⟩,⟨u.1,u.2.trans (by norm_num),m₀⟩,?_,?_⟩
  · change (R:ℝ)^(U x x z + δ) ≤ _
    rw [rpow_add (by positivity : (0:ℝ)<R)]
    exact mul_le_mul (rpow_le_rpow_of_exponent_le e v) (factor_pw hr d h)
      (by positivity) (by positivity)
  exact (factor_log hr d h).trans
    (le_mul_of_one_le_left (zero_le_one.trans (factor_pos hr d h)) (one_le_rpow e w))

namespace Setup
variable (e : Setup N R G h z η δ)
include e

theorem light_price (f : Fits R z D) (v : G^5 < R) :
    Panel.FlatPrice (R,tile R G,tile R G,width D) δ 5
      (span N R G) (span R R G) (fee N R G h δ η) := by
  let p := 2+η-level R G-exponent R G
  have b₁ : U (1-exponent R G) (1-exponent R G) z ≤ p := by
    unfold p
    rw [exponent,ite_eq_left v]
    exact (e.early v).diagonal
  have b₂ : 0 ≤ p := by unfold p;linarith [e.plot.bounds.2.2.2.2,e.plot.pos]
  have x₁ := direct_tile e.pos e.slack h e.diag b₁ b₂ ⟨e.plot.width,e.plot.unit⟩ f
  have y := e.fx
  refine e.squareBill x₁ (by positivity) (e.price_diag ?_) (by omega) (by omega)
  have y₁ : (G:ℝ)*(R:ℝ)^exponent R G*(R:ℝ)^p = (R:ℝ)^2*(R:ℝ)^η := by
    conv_lhs => lhs;lhs;rw [← Short.pow_level e.pos e.rounds]
    rw [← rpow_add e.rpos,← rpow_add e.rpos,
      show level R G + exponent R G + p = 2+η by unfold p;ring,
      rpow_add e.rpos,rpow_two]
  have y₂ := mul_le_mul_of_nonneg_right y₁.le
    (zero_le_one.trans y)
  have y₃ := mul_le_mul_of_nonneg_right e.bounds.2
    (show 0 ≤ (G:ℝ)*(R:ℝ)^p*factor R h δ by positivity)
  linarith only [y₂,y₃]

end Setup


end NR15.Band
