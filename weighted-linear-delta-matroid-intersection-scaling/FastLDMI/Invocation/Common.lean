import FastLDMI.Invocation.Replay

/-! # One finite configuration and one time bound for all interpretations -/

open LDMI
namespace FastLDMI.Invocation
open Global Global.Concrete UniformCost Blocking.Tree.BandInput
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 4500
set_option maxHeartbeats 500000
variable {ε : ℝ}

/-- The public parameters remain finite integers and finite arrays
of integers. Only the interpreter of a partial return varies. -/
abbrev Algorithm (f : Resolver) := Lifted.FastLDMI.IntegerAlgorithm f

def program (f : Resolver) (a : Algorithm f) : Program :=
  Lifted.FastLDMI.Global.Concrete.compiled f a

def text {f : Resolver} (a : Algorithm f) : Listing.Text :=
  Listing.parameters a.val

theorem text_injective {f : Resolver} {a b : Algorithm f} (e : text a = text b) : a = b :=
  Subtype.ext (Listing.parameters_unique e)

/-- Recall the *same* finite settings for every interpretation. -/
theorem instances (s : Scheme ε) (f : Resolver) :
    ∃! a : Algorithm f, text a = s.literals ∧ Fixed (program f a) ε s.bound := by
  obtain ⟨v,h⟩ := Lifted.FastLDMI.UniformCost.specialize f s
    Swift.physicalReader Swift.physicalReader_ok
    (Lifted.FastLDMI.TS2.Plant.code f) (Lifted.FastLDMI.TS2.Plant.valid f)
  exact ⟨⟨s.params,v⟩,⟨rfl,h⟩,fun _ q => text_injective q.1⟩

/-- The ordinary implementation shares the settings and the constant. -/
theorem shared (h : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Fixed (compiled a) ε C ∧
      ∀ f : Resolver, ∃! b : Algorithm f,
        text b = listing a ∧ Fixed (program f b) ε C := by
  obtain ⟨s⟩ := Scheme.exists_of_pos h
  obtain ⟨a,⟨e,v⟩,_⟩ := same_text s Swift.physicalReader Swift.physicalReader_ok
    TS2.Plant.code TS2.Plant.valid
  refine ⟨a,s.bound,s.bound_pos,v,?_⟩
  change listing a = s.literals at e
  rw [e]
  exact instances s

end
end FastLDMI.Invocation
