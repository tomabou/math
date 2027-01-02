import NR15.Root.Consumption
import NR15.Tier.VgSafe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Consumption
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
open NR15.Flag.Ordered NR15.Root NR15.Tier.Market
open NR15.Root.Index (Job)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
    (b : Hybrid F) (α : Passes F σ) (β : NR15.Tier.SignedTerminal.Solver α)
    {d N R G : ℕ} (lim : BandCost.Limits b d N R G)
    {δ C ε : ℝ}
open NR15.Cost Real

def tariff (d : ℕ) (μ : ℝ) (k N R G t : ℕ) :=
  (N:ℝ) * (rootRate d μ R G + (R:ℝ)^(1/2+μ) * t) * (logFactor N:ℝ)^k

variable {k m t : ℕ}
theorem fee_bound (h : k ≤ m) :
    BandCost.fee d ε k N R G ≤ tariff d ε m N R G t := by
  have p : (1:ℝ) ≤ logFactor N := by exact_mod_cast logFactor_pos _
  unfold BandCost.fee tariff
  refine mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)) (pow_le_pow_right₀ p h) (by positivity) ?_
  exact mul_nonneg (by positivity) (add_nonneg (rootRate_nonneg ..) (by positivity))

theorem tariff_bound (h : 15 ≤ m) (l : 1 < R) :
    (N:ℝ)*(logFactor N:ℝ)^15*(R:ℝ)^ε*Board.Phase.budget d R G t ≤
      tariff d ε m N R G t := by
  have p : (1:ℝ) ≤ logFactor N := by exact_mod_cast logFactor_pos _
  have r : (0:ℝ) < R := by positivity
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p h)
    (show 0 ≤ (N:ℝ) * (rootRate d ε R G + (R:ℝ)^(1/2+ε) * t) from
      mul_nonneg (by positivity) (add_nonneg (rootRate_nonneg ..) (by positivity)))
  unfold tariff
  apply le_trans _ y
  unfold Board.Phase.budget rootRate
  rw [add_zero,Real.rpow_add r _ ε,Real.rpow_add r _ ε,Real.sqrt_eq_rpow (R:ℝ)]
  exact le_of_eq (by ring)

end NR15.Root.Consumption
