import GMP.Cycles

/-! # Cycles with one and two labelled occurrences -/

namespace CycleChecks

open GMP GMP.Instance

def loop : Instance Bool Unit := ⟨fun _ => (false,false)⟩

def doubled : Instance Bool Unit := ⟨fun (_,b) => (b,!b)⟩

example : loop.HasCycle {((),false)} :=
  ⟨((),false),∅,{false},false,false,by decide,.point false,by decide,Or.inl rfl⟩

example : doubled.HasCycle (positions ({()} : Finset Unit)) := by
  refine ⟨((),true),{((),false)},insert false {true},false,true,?_,?_,?_,Or.inl rfl⟩
  · decide
  · exact SimplePath.step (G := doubled) (e := ((),false)) (U := ∅) (A := {true})
      (x := false) (y := true) (z := true) (Or.inl rfl) (by decide) (by decide) (.point true)
  · decide

example : ¬ doubled.HasCycle {((),false)} := by
  apply (doubled.forest_iff_no_cycle _).mp
  intro T h ne
  obtain ⟨x,hx⟩ := ne
  have eq : x = ((),false) := Finset.mem_singleton.mp (h hx)
  subst x
  have full : T = {((),false)} :=
    Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr hx)
  subst T
  exact ⟨false,by simp [degree,endsAt,doubled]⟩

end CycleChecks
