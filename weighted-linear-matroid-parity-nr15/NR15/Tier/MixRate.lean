import NR15.Tier.MixAngle
import NR15.Tier.MixExpose
/-! Convert the two charges to the same root tariff. The positive
slack in the child exponent is reused by the rectangular passes. -/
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

def fee (d : ℕ) (μ : ℝ) (k N R G : ℕ) :=
  N*rootRate d μ R G * (logFactor N:ℝ)^k

variable (h : 1 < R) (p : 0 < G) (g : G ≤ R)
  (w : R ≤ N) (m : 0 < μ)
include h p w m

omit w in
theorem base (d : ℕ) : (R:ℝ) ≤ rootRate d μ R G :=
  (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast p))).trans
    (rate_setup d G (Nat.zero_lt_of_lt h) m.le)

omit w in
theorem narrow {r n t : ℕ} (k : ℕ) (d : ℕ)
    (u : r ≤ R) (l : n+r ≤ N) (f : t = selectGate d R G) :
    Narrow.tariff (beta d + μ) k r n t ≤ 2*fee d μ k N R G := by
  have e := rate_child (v:=(t:ℝ)) d (g:=G) (Nat.zero_lt_of_lt h) m.le
    (by positivity) (by rw [f])
  have z : (t:ℝ)^(beta d + μ) + r ≤ 2*rootRate d μ R G := by
    rw [two_mul]
    exact add_le_add e ((Nat.cast_le.mpr u).trans (base h p m d))
  unfold Narrow.tariff fee
  have t : (n:ℝ) ≤ N := Nat.cast_le.mpr ((Nat.le_add_right n r).trans l)
  have a : (logFactor (n+r):ℝ) ≤ logFactor N := Nat.cast_le.mpr (logFactor_mono l)
  refine (mul_le_mul (mul_le_mul z t (by positivity)
    (mul_nonneg (by norm_num) (rootRate_nonneg _ _ _ _)))
    (pow_le_pow_left₀ (by positivity) a _) (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) (rootRate_nonneg _ _ _ _)) (by positivity))).trans ?_
  exact le_of_eq (by ring)

include g
theorem rectangle (d : ℕ) (t : 1 ≤ k) :
    Passage.total N R (angle R G) μ ≤ 34*fee d μ k N R G := by
  have z := contact h p g d N (show (0:ℝ) ≤ 0 from le_rfl) μ
  rw [zero_add] at z
  have a : (logFactor R:ℝ) ≤ (logFactor N:ℝ)^k := by
    exact (Nat.cast_le.mpr (logFactor_mono w)).trans
      ((pow_one _).symm.le.trans (pow_le_pow_right₀
        (show (1:ℝ) ≤ logFactor N by exact_mod_cast logFactor_pos _) t))
  exact z.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left a (mul_nonneg (by positivity) (rootRate_nonneg _ _ _ _)))
    (by norm_num))

end BandCost
end NR15.Tier.Market
