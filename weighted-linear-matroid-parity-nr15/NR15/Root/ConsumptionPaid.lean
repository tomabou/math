import NR15.Root.ConsumptionCost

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
open NR53.Substitute.Pool BandCost
variable {I : Type*} (a : I → Hybrid F) {d : ℕ} {μ : ℝ}
  (K : I → Grid F) (good : ∀ i, Window.Stored (warehouse (a i).a.d.x) (K i))
  (α : Passes F σ) (β : NR15.Tier.SignedTerminal.Solver α)
  {N R G : I → ℕ} (s : Boot.Safe d σ μ)
  (v : ∀ i, Limits (a i) d (N i) (R i) (G i))

def degree := max 15 (Desk.degree α β)
abbrev request (N R G : I → ℕ) (i : I) := (((a i).output α β (R i),N i),R i,G i)
def price (d : ℕ) (μ : ℝ) (k : ℕ) (N R G : I → ℕ) (y : I → Root.Output) (i : I) :=
  tariff d μ k (N i) (R i) (G i) (chosen (a i).a.d.t.pairs (y i).2.1).card

include v
theorem paid (h : 0 < μ) :
    ∃ y : I → Port.Answer, (∀ i, (a i).success α β (G i) (y i)) ∧
      Paid F (request a α β N R G) y
        (price a d μ (degree α β) N R G (fun i => (a i).answer α β (y i))) := by
  obtain ⟨C,hc,J,u⟩ := result F h
  choose y t succ exec bound using fun i => u (a i) α β (v i)
  refine ⟨y,succ,?_⟩
  have r : Paid F (request a α β N R G) y (fun i => (t i:ℝ)) :=
    J.pay.paid fun i => ⟨t i,exec i,le_refl _⟩
  apply r.grow ⌈C⌉₊
  intro i
  apply le_trans (bound i)
  rw [mul_assoc C,mul_assoc C,mul_assoc C]
  have b := tariff_bound (N:=N i) (G:=G i) (ε:=μ) (d:=d)
    (t:=(chosen (a i).a.d.t.pairs ((a i).answer α β (y i)).2.1).card)
    (show 15 ≤ degree α β from le_max_left ..) (v i).scale
  exact mul_le_mul (Nat.le_ceil C) b (by unfold Board.Phase.budget Cost.rootRate; positivity)
    (Nat.cast_nonneg _)

end NR15.Root.Consumption
