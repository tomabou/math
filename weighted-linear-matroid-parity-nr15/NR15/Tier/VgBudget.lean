import NR15.Tier.VgClear
import NR15.Tier.VfView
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
  (α : Passes F σ) (β : SignedTerminal.Solver α) (N R : I → ℕ) (θ : I → ℝ) (δ : ℝ)
abbrev bill (i : I) := Passage.total (N i) (R i) (θ i) δ
abbrev blends (i : I) : Blend F := trimBlend ((a i).blend α β)
abbrev base (i : I) := (a i).a.basic
abbrev maps (i : I) : Gallery F := trimMaps ((a i).gallery α β)
abbrev panels (i : I) := (maps a α β i,R i)
abbrev amounts (i : I) := (base a i,blends a α β i)
abbrev request (K : I → Grid F) (i : I) := ((((base a i,K i),(a i).a.gate),(a i).w),R i)
abbrev first (i : I) := Gallery.leftIn (maps a α β i) (R i)
abbrev last (i : I) := Gallery.rightIn (maps a α β i) (R i)
abbrev output (i : I) := (a i).output α β (R i)

variable {N R θ δ} (p : 0 < δ) (v : ∀ i, (a i).Bounds (N i) (R i) (θ i))
include p v
theorem budget : Budget (bill N R θ δ) := fun i => (v i).fee p
theorem first_product :
    Paid F (first a α β R) (fun i => Passage.product (first a α β R i))
      (bill N R θ δ) :=
  Passage.pay_product _ p (fun i => by
    apply first_valid (x:=(a i).gallery α β) (R:=R i)
    exact (a i).dark_valid α β (v i) (v i).width)

theorem last_product :
    Paid F (last a α β R) (fun i => Passage.product (last a α β R i))
      (bill N R θ δ) :=
  Passage.pay_product _ p (fun i => by
    apply second_valid (x:=(a i).gallery α β) (R:=R i)
    exact (a i).all_valid α β (v i) ((v i).dark α β))

end Erased
end NR15.Tier.Market


