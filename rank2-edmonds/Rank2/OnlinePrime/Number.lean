import Rank2.Merge.Number

/-! Read the next label by mixed-radix arithmetic. A search that
stops early never constructs the rest of the enumeration. -/
set_option autoImplicit false
namespace Rank2.Online
open Merge.Formula
variable {I : Type} [Numbered I]

@[simp] theorem in_indices (i : I) : i ∈ indices I :=
  List.mem_ofFn.mpr (Numbered.code.symm.surjective i)

@[simp] theorem size_indices [Fintype I] : (indices I).length = Fintype.card I := by
  rw [indices,List.length_ofFn,Numbered.size_card]

end Rank2.Online

