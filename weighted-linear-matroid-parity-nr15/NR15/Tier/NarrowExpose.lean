import NR15.Tier.NarrowScale
import NR15.Tier.WT1
/-! End-to-end cost of the selective weighted read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Narrow
variable (a : Narrow F) (α : Passes F σ) (β : SignedTerminal.Solver α)

variable {I : Type*} (w : I → Narrow F) (j q : I → ℕ) (c : ℕ)
  (h : 3/2 ≤ σ)
  (u : ∀ i, Restart.Short (warehouse (w i).d.x) (j i * Rounds.increment (q i)))
  (b : ∀ i, j i ≤ c*((w i).d.t.pairs+(w i).d.t.rows))
  (e : ∀ i, q i ≤ c*((w i).d.t.pairs+(w i).d.t.rows))
include u b e h

def overhead (σ : ℝ) (k C c : ℕ) :=
  factor σ (8*(c+2+1))*((C+1)*C*(C+1)^k)

theorem expense {r p : I → ℕ} {C : ℕ} (l : ∀ i, (w i).d.R₀ ≤ C*r i)
    (m : ∀ i, (w i).d.N₀ ≤ C*p i) (i : I) :
    (w i).bill α β ≤ (overhead σ (Desk.degree α β) C c:ℝ) *
      tariff σ (Desk.degree α β) (r i) (p i) (w i).gate :=
  (w i).adjust α β (by linarith) (Desk.short_bound (fun i => (w i).d) j q c u b e i)
    (l i) (m i)

theorem display {r p : I → ℕ} {C : ℕ} (l : ∀ i, (w i).d.R₀ ≤ C*r i)
    (m : ∀ i, (w i).d.N₀ ≤ C*p i) :
    Paced F (fun i => (w i).request) (fun i => (w i).vault α β)
      (fun i => tariff σ (Desk.degree α β) (r i) (p i) (w i).gate)
      (fun i => Digit.lag α.delay (r i) (p i)) :=
  higher_reserve (((pay_vault α β h).pull w).grow _ (expense α β w j q c h u b e l m))
    ((C+1)^α.delay) (fun i => Digit.limit_le _ (l i) (m i))

theorem at_stage :
    Paced F (fun i => (w i).request) (fun i => (w i).vault α β)
      (fun i => tariff σ (Desk.degree α β) (w i).d.t.x.rows (w i).d.t.x.pairs (w i).gate)
      (fun i => (w i).d.t.limit α.delay) :=
  display α β w j q c h u b e (C:=288) (r:=fun i => (w i).d.t.x.rows)
    (p:=fun i => (w i).d.t.x.pairs) (fun i => (w i).d.outer_dimensions.1)
    (fun i => (w i).d.outer_dimensions.2)

end Narrow
end NR15.Tier.Market

