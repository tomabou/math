import NR15.Tier.VgBlock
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
namespace Erased
variable {I : Type*} (a : I → Hybrid F)
  (α : Passes F σ) (β : SignedTerminal.Solver α) {N R : I → ℕ}
  {θ : I → ℝ} {δ : ℝ}
  (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
include p v



theorem pay_result : Paid F (panels a α β R)
    (fun i => Gallery.result (maps a α β i) (R i)) (bill N R θ δ) :=
  Abstract.pay_result (maps a α β) (budget a p v)
    (fun i => (v i).area p (v i).height (v i).width)
    (fun i => (v i).area p ((v i).dark α β) (v i).width)
    (fun i => (v i).area p ((v i).dark α β) ((v i).len α β))
    (pay_colors a α β p v) (first_product a α β p v) (last_product a α β p v)

end Erased
end NR15.Tier.Market

