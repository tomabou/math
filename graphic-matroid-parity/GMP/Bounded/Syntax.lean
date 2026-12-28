import GMP.Bounded.Library

/-! # Checking both branches of the three direct programs -/

namespace GMP.Execution.Bounded

private theorem clean_header (F : Type) : Constants.literals (header F) = [] := by
  simp [header,triple,Constants.literals,Constants.term,Constants.view,Constants.fields]

private theorem clean_load (F : Type) : Constants.term (load F) = [] := by
  simp [load,dataTerm,position,index,twoMore,triple,Constants.term,Constants.view,Constants.fields]

private theorem clean_update (F : Type) : Constants.literals (update F) = [] := by
  simp [update,place_small,Constants.literals,Constants.term,Constants.view,Constants.transfer]

theorem syntax_checked (F : Type) : Library F :=
  ⟨⟨rfl,clean_header F⟩,⟨rfl,clean_load F⟩,⟨rfl,clean_update F⟩⟩

end GMP.Execution.Bounded
