import NR53.FirstRoom

/-! Absorb the private rows, duplicated columns, and power-of-twelve padding into the absolute multiplicative constant. The logarithm may use the original dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phase.Trial
open Finset Snapshot Ordinary Launch
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {k : ℕ}
open Packing
variable (x : Trial F)

theorem original_size :
    x.maxRow ≤ 1100000*x.source.val.rows ∧ x.maxSpan ≤ 1100000*width x.source := by
  have w : height x.source.val ≤ x.source.val.rows := min_le_left _ _
  have u : height x.source.val ≤ width x.source := min_le_right _ _
  have l := x.initial_size.1
  have y := x.rows
  have z := x.pairs
  change 40960*(x.x.rows+extra x.a+extra x.a) ≤ _ ∧
    40960*(x.x.rows+extra x.a+extra x.a+2*(x.x.pairs+extra x.a)) ≤ _
  unfold width at u ⊢
  unfold m at l
  omega

def amplification (δ : ℝ) (k : ℕ) := (k:ℝ)^((5:ℝ)/3+δ)*k*((k:ℝ)+1)^2

theorem inflate (e : 0 < δ) (j : x.maxRow ≤ k*x.source.val.rows)
    (u : x.maxSpan ≤ k*width x.source) :
    x.reserveAt δ ≤ amplification δ k * allowance δ 2 x.source := by
  have h : (logFactor x.maxSpan:ℝ) ≤ ((k:ℝ)+1)*logFactor (size x.source) := by
    exact_mod_cast logFactor_scale (u.trans (Nat.mul_le_mul_left k (Nat.le_add_right _ _)))
  have r : (x.maxRow:ℝ) ≤ (k:ℝ)*x.source.val.rows := by exact_mod_cast j
  have n : (x.maxSpan:ℝ) ≤ (k:ℝ)*width x.source := by exact_mod_cast u
  calc
    _ ≤ ((k:ℝ)*x.source.val.rows)^(5/3+δ) * (k*width x.source) *
        (((k:ℝ)+1)*logFactor (size x.source))^2 := by
      unfold reserveAt envelope
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      unfold amplification allowance
      ring

end NR53.Phase.Trial
