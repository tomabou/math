import NR15.Tier.VfCells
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
variable (α : Passes F σ) (β : SignedTerminal.Solver α)
  {I : Type*} (w : I → Narrow F) (K : I → Grid F)
  (v : ∀ i, Window.Stored (warehouse (w i).d.x) (K i))
  (j q : I → ℕ) (c : ℕ)
  (h : 3/2 ≤ σ)
  (u : ∀ i, Restart.Short (warehouse (w i).d.x) (j i * Rounds.increment (q i)))
  (b : ∀ i, j i ≤ c*((w i).d.t.pairs+(w i).d.t.rows))
  (e : ∀ i, q i ≤ c*((w i).d.t.pairs+(w i).d.t.rows))
include v u b e h

theorem at_bare :
    Paced F (fun i => (((w i).basic,K i),(w i).gate)) (fun i => (w i).journal α β)
      (fun i => tariff σ (Desk.degree α β) (w i).d.t.x.rows (w i).d.t.x.pairs (w i).gate)
      (fun i => (w i).d.t.limit α.delay) := by
  let m := fun i => (⟨w i,K i,v i⟩ : Sight F)
  have a (i) := (w i).d.outer_dimensions
  have t := expense α β w j q c h u b e (C:=288) (fun i => (a i).1) (fun i => (a i).2)
  exact higher_reserve (((Sight.pay_vault α β h).pull m).grow _ t)
    ((288+1)^α.delay) (fun i => Digit.limit_le _ (a i).1 (a i).2)

end Narrow
end NR15.Tier.Market
