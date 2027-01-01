import FastLDMI.Audit.UniformCost.Universal
import FastLDMI.Global.Concrete.Listing

/-! # The finite scalar literal list is common as well as the real coefficient -/

namespace FastLDMI.UniformCost
open Global.Concrete
open Blocking.Tree.BandInput.Swift (Reader Available)
noncomputable section
set_option synthInstance.maxSize 2300

variable {ε : ℝ}

def Scheme.literals (s : Scheme ε) : Listing.Text := Listing.parameters s.params

theorem same_text (s : Scheme ε) (ω : Reader) (sw : Available ω)
    (p : TS2.Plant.Code) (v : p.Valid) :
    ∃! x : Settings ω p v,
      Listing.literal x = s.literals ∧ Fixed (compiled x) ε s.bound := by
  obtain ⟨hp,h⟩ := specialize s ω sw p v
  exact ⟨⟨s.params,hp⟩,⟨rfl,h⟩,fun _ k => Listing.literal.injective k.1⟩

/-- Each pair of implementations has a unique specialization at the chosen
literal list. Different valid implementations need not break ties identically. -/
theorem uniform_listing (h : 0 < ε) :
    ∃ (text : Listing.Text) (C : ℝ), 0 < C ∧
      ∀ ω : Reader, Available ω → ∀ (p : TS2.Plant.Code) (v : p.Valid),
        ∃! x : Settings ω p v, Listing.literal x = text ∧ Fixed (compiled x) ε C := by
  obtain ⟨s⟩ := Scheme.exists_of_pos h
  exact ⟨s.literals,s.bound,s.bound_pos,same_text s⟩

end
end FastLDMI.UniformCost
