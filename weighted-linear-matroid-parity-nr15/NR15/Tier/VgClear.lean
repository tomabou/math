import NR15.Tier.VfView
import NR15.Tier.MixSafe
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
def trimBook (x : Book F) : Book F :=
  (x.1,x.2.1,x.2.2.1,Mini.slab x.2.2.2.1,x.2.2.2.2)

def trimVault (x : Vault F) : Vault F := (x.1,trimBook x.2.1,x.2.2)
def trimBlend (x : Blend F) : Blend F := ((trimVault x.1.1,x.1.2),x.2)
def trimMaps (x : Gallery F) : Gallery F := (trimBlend x.1,x.2)
def trimPass (x : Passage F) : Passage F := (x.1,(trimBlend x.2.1.1,x.2.1.2),x.2.2)
theorem restored (d : Narrow F) (α : Passes F σ) (β : SignedTerminal.Solver α) :
    d.journal α β = trimVault (d.vault α β) := rfl

theorem shades_eq (x : Blend F) : Blend.shades (trimBlend x) = Blend.shades x := rfl

theorem trim_valid {N : ℕ} {θ : ℝ} {x : Passage F} (v : Passage.Valid x N θ) :
    Passage.Valid (trimPass x) N θ := by
  exact ⟨v.scale,v.high,v.width,v.lines,v.space,v.ready⟩

theorem left_in (x : Gallery F) (R : ℕ) :
    Gallery.leftIn (trimMaps x) R = trimPass (Gallery.leftIn x R) := by
  unfold Gallery.leftIn
  rw [Gallery.colors,show (trimMaps x).1 = trimBlend x.1 from rfl,shades_eq]
  rfl

theorem first_valid {N R : ℕ} {θ : ℝ} {x : Gallery F}
    (v : Passage.Valid (Gallery.leftIn x R) N θ) :
    Passage.Valid (Gallery.leftIn (trimMaps x) R) N θ := by
  rw [left_in]
  exact trim_valid v

theorem second_valid {N R : ℕ} {θ : ℝ} {x : Gallery F}
    (v : Passage.Valid (Gallery.rightIn x R) N θ) :
    Passage.Valid (Gallery.rightIn (trimMaps x) R) N θ := by
  unfold Gallery.rightIn
  rw [Gallery.colors,show (trimMaps x).1 = trimBlend x.1 from rfl,shades_eq]
  exact ⟨v.scale,v.high,v.width,v.lines,v.space,v.ready⟩

end Erased
end NR15.Tier.Market
