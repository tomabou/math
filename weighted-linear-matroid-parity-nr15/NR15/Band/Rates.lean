import NR15.Band.Sizes
import NR15.Track.Launch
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

def factor (R h : ℕ) (δ : ℝ) := (R:ℝ)^δ * logFactor R * (h+1:ℝ)
def rate (R h : ℕ) (δ η : ℝ) := 4096 * (R:ℝ)^η * factor R h δ

theorem rad (hr : 1 < R) (d : 0 < δ) : 1 ≤ (R:ℝ)^δ :=
  one_le_rpow (Short.radix hr).le d.le

theorem factor_pw (hr : 1 < R) (d : 0 < δ) (h : ℕ) :
    (R:ℝ)^δ ≤ factor R h δ := by
  have p : (1:ℝ) ≤ logFactor R := by exact_mod_cast logFactor_pos R
  exact (le_mul_of_one_le_right (by positivity) p).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

theorem factor_pos (hr : 1 < R) (d : 0 < δ) (h : ℕ) :
    1 ≤ factor R h δ := (rad hr d).trans (factor_pw hr d h)

theorem factor_log (hr : 1 < R) (d : 0 < δ) (h : ℕ) :
    (logFactor R:ℝ) ≤ factor R h δ :=
  (le_mul_of_one_le_left (by positivity) (rad hr d)).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

theorem factor_heap (hr : 1 < R) (d : 0 < δ) (h : ℕ) :
    (h:ℝ) ≤ factor R h δ := by
  have v := (rad hr d).trans (le_mul_of_one_le_right (by positivity)
    (show (1:ℝ) ≤ logFactor R by exact_mod_cast logFactor_pos R))
  exact (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left (by positivity) v)

theorem rate_le (hr : 1 < R) (d : 0 < δ) (y : 0 ≤ η) (h : ℕ) :
    factor R h δ ≤ rate R h δ η := by
  have v := one_le_rpow (Short.radix hr).le y
  exact le_mul_of_one_le_left (zero_le_one.trans (factor_pos hr d h)) (by linarith)

theorem rate_pos (hr : 1 < R) (d : 0 < δ) (y : 0 ≤ η) (h : ℕ) :
    1 ≤ rate R h δ η := (factor_pos hr d h).trans (rate_le hr d y h)

theorem priced (hr : 1 < R) (d : 0 < δ) (_y₀ : 0 ≤ η) (h : ℕ)
    (s₁ : Sizes R x a) (s₂ : Sizes R y b)
    (v : U x y z ≤ x+y+η) :
    (R:ℝ)^(U y x z + δ) ≤ a*b*rate R h δ η := by
  have v₁ := (Short.radix hr).le
  have v₂ : (0:ℝ) < R := by positivity
  rw [Short.Kind.swap,rpow_add v₂]
  have t₁ := rpow_le_rpow_of_exponent_le v₁ v
  rw [rpow_add v₂,rpow_add v₂] at t₁
  have t₂ := t₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul s₁.covers s₂.covers (by positivity) (by positivity)) (by positivity))
  have t₃ := mul_le_mul t₂ (factor_pw hr d h) (by positivity) (by positivity)
  unfold rate
  linarith only [t₃,show 0 ≤ (a:ℝ)*b*(R:ℝ)^η*factor R h δ by
    have := factor_pos hr d h;positivity]

theorem priced_tile (hr : 1 < R) (d : 0 < δ) (y₀ : 0 ≤ η) (h : ℕ)
    (s₁ : Sizes R x a) (s₂ : Sizes R y b)
    (v : U x y z ≤ x+y+η) (u : 0 ≤ z ∧ z ≤ 1) (m₀ : (m:ℝ) ≤ (R:ℝ)^z)
    (y₁ : a*b*rate R h δ η ≤ τ) :
    Batch.Tile δ 5 (R,a,b,m) x y z τ := by
  refine ⟨Nat.zero_lt_of_lt hr,s₁.pos,s₂.pos,⟨s₁.range.1,?_,s₁.fits⟩,
    ⟨s₂.range.1,?_,s₂.fits⟩,⟨u.1,?_,m₀⟩,(priced hr d y₀ h s₁ s₂ v).trans y₁,?_⟩
  · exact s₁.range.2.trans (by norm_num)
  · exact s₂.range.2.trans (by norm_num)
  · exact u.2.trans (by norm_num)
  have y₂ : (1:ℝ) ≤ a*b := by exact_mod_cast Nat.mul_pos s₁.pos s₂.pos
  exact ((factor_log hr d h).trans (rate_le hr d y₀ h)).trans
    ((le_mul_of_one_le_left (zero_le_one.trans (rate_pos hr d y₀ h)) y₂).trans y₁)


end NR15.Band
