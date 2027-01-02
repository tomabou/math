import NR15.Tier.MixRate
/-! Band input and the final charge estimate. -/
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

structure Limits (b : Hybrid F) (d N R G : ℕ) : Prop where
  stage : 2^20*(b.a.d.t.x.rows+1) ≤ R
  width : 288*b.a.d.t.x.pairs ≤ N
  extent : b.a.d.t.x.pairs + b.a.d.t.x.rows ≤ N
  high : R ≤ N
  low : 0 < G
  count : G ≤ R
  gate : b.a.gate = selectGate d R G

namespace Limits
variable {b : Hybrid F} (v : Limits b d N R G)
include v

theorem scale : 1 < R := by have := v.stage;omega

theorem bounds : b.Bounds N R (angle R G) := by
  have x := b.a.d.outer_dimensions.1
  have y := b.a.d.outer_dimensions.2.trans v.width
  have e := v.stage
  rw [b.a.d.R_eq] at x
  unfold Desk.N₀ at y
  refine ⟨v.scale,v.high,by omega,?_,by omega,by omega,nonneg v.scale v.low,?_⟩
  · change b.a.d.n ≤ _
    omega
  rw [v.gate]
  exact gate_fit v.scale v.low _

theorem budget (m : 0 < μ) (k : ℕ) : 1 ≤ fee d μ k N R G := by
  have one : (1:ℝ) ≤ R := by exact_mod_cast v.scale.le
  have t := one.trans (Nat.cast_le.mpr v.high)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le t (one.trans (base v.scale v.low m d)))
    (one_le_pow₀ (by exact_mod_cast logFactor_pos N))

theorem covers (m : 0 < μ) (k : ℕ) : (R:ℝ) ≤ fee d μ k N R G := by
  apply le_trans (base v.scale v.low m d)
  have e : (1:ℝ) ≤ N := by exact_mod_cast v.scale.le.trans v.high
  exact (le_mul_of_one_le_left (rootRate_nonneg _ _ _ _) e).trans
    (le_mul_of_one_le_right (mul_nonneg (by positivity) (rootRate_nonneg _ _ _ _))
      (one_le_pow₀ (by exact_mod_cast logFactor_pos N)))

theorem wide (m : 0 < μ) (k : ℕ) :
    Narrow.tariff (beta d+μ) k b.a.d.t.x.rows b.a.d.t.x.pairs b.a.gate ≤
      2*fee d μ k N R G :=
  narrow v.scale v.low m k d (by have := v.stage;omega) v.extent v.gate

theorem thin (m : 0 < μ) (l : 1 ≤ k) :
    Passage.total N R (angle R G) μ ≤ 34*fee d μ k N R G :=
  rectangle v.scale v.low v.count v.high m d l

end Limits
end BandCost
end NR15.Tier.Market
