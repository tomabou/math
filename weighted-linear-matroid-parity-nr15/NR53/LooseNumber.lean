import NR53.RootAnswer

/-! The free row labels of the auxiliary ordinary problem are
an interval. This reindexing never changes their order. -/
set_option autoImplicit false
namespace NR53.Rack.Loom
open Finset Matrix Skew Skew.Fan
variable {F I : Type} (x : Loom F)

abbrev Leftovers := ↥(loose x.r x.k)

def position (i : x.Leftovers) : Fin x.s :=
  ⟨i.val.val - 2*x.k,by
    have := i.val.isLt
    have := single.mp i.property
    unfold r at *
    omega⟩

theorem position_bij : Function.Bijective x.position := by
  constructor
  · intro i j e
    have v : i.val.val - 2*x.k = j.val.val - 2*x.k := congrArg Fin.val e
    have := single.mp i.property
    have := single.mp j.property
    exact Subtype.ext (Fin.ext (by omega))
  · intro j
    let i : Fin x.r := ⟨2*x.k+j.val,by unfold r; omega⟩
    have q : i ∈ loose x.r x.k := single.mpr (Nat.le_add_right _ _)
    exact ⟨⟨i,q⟩,Fin.ext (Nat.add_sub_cancel_left _ _)⟩

noncomputable def numbering : x.Leftovers ≃ Fin x.s := Equiv.ofBijective _ x.position_bij

variable {x} {d : Fan I (Fin x.a) (Fin x.h)} (o : x.Index d) (u : Fin x.s → I)

end NR53.Rack.Loom
