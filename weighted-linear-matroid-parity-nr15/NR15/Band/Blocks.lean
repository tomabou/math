import NR15.Band.Ceil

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

theorem div_le (h : n ≤ R) : n*Short.slice R n ≤ R := by
  rw [Short.slice,ite_eq_right h.not_gt]
  exact Nat.mul_div_le _ _

namespace Case
variable (case₁ : Case R G z η)
include case₁

theorem cover : R ≤ 2*G*(splits R G)^2*ordinary R G := by
  rw [mul_assoc 2 G]
  exact lower (Nat.zero_lt_of_lt case₁.pos) (Nat.mul_pos case₁.rounds (pow_pos case₁.setup _))

theorem area : splits R G * tile R G ≤ R := div_le case₁.fits

theorem chunk : G*(splits R G)^2*ordinary R G ≤ 16*R := by
  rcases le_or_gt (G*(splits R G)^2) R with h|h
  · exact (div_le h).trans (by omega)
  rw [ordinary,Short.slice,ite_eq_left h,mul_one]
  have v := case₁.plot.cap
  have b₁ := rpow_le_rpow_of_exponent_le (Short.radix case₁.pos).le v
  rw [rpow_add case₁.rpos,Short.pow_level case₁.pos case₁.rounds,mul_comm (2:ℝ),rpow_mul case₁.rpos.le,
    rpow_two,rpow_one] at b₁
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) case₁.bounds.2 2)
    (Nat.cast_nonneg (α:=ℝ) G)
  exact_mod_cast (show (G:ℝ)*(splits R G:ℝ)^2 ≤ 16*R by linarith only [b₁,e])

end Case

namespace Setup
variable (e : Setup N R G h z η δ)
include e
theorem squareBill {v : ℝ}
    (t : Batch.Tile δ 5 (r,tile R G,tile R G,w) x y v p)
    (f : 0 ≤ p) (g : 65536*N*p ≤ R*τ)
    (a₁ : n ≤ 2*span N R G) (a₂ : m ≤ 2*span R R G) :
    Panel.FlatPrice (r,tile R G,tile R G,w) δ 5 n m τ := by
  have y₁ := lower (Nat.zero_lt_of_lt e.pos) e.setup
  have a₃ := e.area
  refine flat (L:=splits R G) t (Nat.zero_lt_of_lt e.pos) (by omega)
    (by unfold tile;linarith only [y₁,Nat.zero_le R]) e.fit ?_ ?_ f g
  · have t₁ := (span_bounds e.setup (e.fits.trans e.fit)).2
    linarith only [t₁,Nat.mul_le_mul_left (splits R G) a₁]
  have t₁ := (span_bounds e.setup e.fits).2
  linarith only [t₁,Nat.mul_le_mul_left (splits R G) a₂]

theorem price_diag (g₁ : (G:ℝ)*splits R G*p ≤ 4*(R:ℝ)^2*(R:ℝ)^η*factor R h δ) :
    65536*N*p ≤ R*fee N R G h δ η := by
  have r := e.rpos
  have t : (0:ℝ) < G := by exact_mod_cast e.rounds
  have x₁ : (0:ℝ) < splits R G := by exact_mod_cast e.setup
  have y : (R:ℝ) ≤ 2*G*(splits R G:ℝ)^2*ordinary R G := by exact_mod_cast e.cover
  have p₀ := e.fx
  have e₁ := mul_le_mul_of_nonneg_left g₁ (Nat.cast_nonneg (α:=ℝ) N)
  have e₂ := mul_le_mul_of_nonneg_left y
    (show 0 ≤ (N:ℝ)*R*(R:ℝ)^η*factor R h δ by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (G:ℝ)*splits R G by positivity)
  unfold fee rate
  linarith only [e₁,e₂,show 0 ≤ (N:ℝ)*(R:ℝ)^2*(R:ℝ)^η*factor R h δ by positivity]

end Setup


end NR15.Band
