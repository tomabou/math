import NR15.Tier.MixCost
import NR15.Cost.Call
/-! The cost of both rectangular passes is bounded by the band
budget, including at the first integral gate and at gate zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace BandCost
open NR15.Cost NR15.Root.Short Real
variable {R G d N k : ℕ} {μ δ θ : ℝ}

def angle (R G : ℕ) : ℝ :=
  if G^8 < R then 0 else if G^5 < R then 1/2 else 1/2 + level R G/2

variable (h : 1 < R) (p : 0 < G)
include h p

theorem nonneg : 0 ≤ angle R G := by
  have := level_pos h p
  unfold angle
  split_ifs <;> linarith

theorem gate_fit (d : ℕ) : (selectGate d R G:ℝ) ≤ (R:ℝ)^(angle R G) := by
  have r : (0:ℝ) < R := by exact_mod_cast Nat.zero_lt_of_lt h
  unfold selectGate angle
  split_ifs
  · simp
  · simpa [sqrt_eq_rpow] using (gate_upper d R 1).1
  rw [rpow_add r,← sqrt_eq_rpow,div_eq_mul_one_div (level R G),rpow_mul r.le,
    pow_level h p,← sqrt_eq_rpow]
  exact (gate_upper d R G).1

theorem low (k : ℕ) (t : R ≤ G^k) : 1 ≤ level R G * k := by
  rw [← rpow_le_rpow_left_iff (radix h),rpow_one,rpow_mul_natCast (by positivity),pow_level h p]
  exact_mod_cast t

variable (g : G ≤ R)
include g

theorem angle_fit : angle R G ^ 2 / 4 ≤ level R G / 2 := by
  have u := level_pos h p
  have l := (le_max_right _ _).trans (width_le h p g)
  unfold angle
  split
  · norm_num
    linarith
  next e =>
    split
    · have y := low h p 8 (le_of_not_gt e)
      norm_num at y
      linarith
    next w =>
      have y := low h p 5 (le_of_not_gt w)
      norm_num at y
      nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr y)]

theorem exp_bound : (R:ℝ)^(angle R G ^ 2 / 4) ≤ √(G:ℝ) := by
  apply le_trans (rpow_le_rpow_of_exponent_le (radix h).le (angle_fit h p g))
  rw [div_eq_mul_one_div,rpow_mul (by positivity),pow_level h p,sqrt_eq_rpow]

theorem contact (d N : ℕ) (q : 0 ≤ μ) (δ : ℝ) :
    Passage.total N R (angle R G) δ ≤
      34 * (N * rootRate d (μ+δ) R G * logFactor R) := by
  have r : (0:ℝ) < R := by exact_mod_cast Nat.zero_lt_of_lt h
  have e : rootRate d (μ+δ) R G = rootRate d μ R G * (R:ℝ)^δ := by
    rw [rootRate,rootRate,← add_assoc,rpow_add r]
    ring
  unfold Passage.total Thin.rate
  rw [rpow_add r,e]
  calc
    _ ≤ (N:ℝ)*R * (34 * (√(G:ℝ) * (R:ℝ)^δ) * logFactor R) := by
      gcongr
      exact exp_bound h p g
    _ = 34 * (N * ((R * √(G:ℝ)) * (R:ℝ)^δ) * logFactor R) := by ring
    _ ≤ _ := by
      gcongr
      exact rate_setup d G (Nat.zero_lt_of_lt h) q

end BandCost
end NR15.Tier.Market
