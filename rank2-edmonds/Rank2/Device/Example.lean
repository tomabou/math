import Rank2.Compiled
import Rank2.Internal.SupportExample

/-! A test of the full result specification on an arbitrary base field. -/
set_option autoImplicit false
namespace Rank2.Device.Image
open Pencil.SupportExample
variable {K : Type} [Field K] [DecidableEq K]

/-- Every valid image, at every precision, returns the same mask on
diag(X₀+X₁, X₀+X₂). The single variable X₀ also suffices for rank two. -/
theorem support_example (i : Device.Image) (h : K → ℕ) :
    (i.program.run true K h (data K)).val = (2,![false,true,true]) ∧
      Pencil.rank (data K) ![true,false,false] = 2 := by
  obtain ⟨_,_,_,hu⟩ := i.sound
  obtain ⟨_,_,hq,_⟩ := (hu true).2.choose_spec 2 2 3
  obtain ⟨hr,_,hs⟩ := hq K (data K) h
  have hy := hs rfl
  have hf := Pencil.first_iff.mpr
    ⟨hy.preserves.trans hr,fun _ ht => hy.first _ (ht.trans hr.symm)⟩
  obtain ⟨he,hb,hc,_⟩ := returned K hf
  exact ⟨Prod.ext (hy.preserves.symm.trans hb) he,hc⟩

end Rank2.Device.Image

