import NR15.Flag.OrderedBasis

/-! Prefix-preserving substitutions retain independence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}

namespace Copy
variable [Finite I] {u : ↥(greedy F v key) → V}
    (a : Copy F v key u)
include a

theorem independent (inj : Function.Injective key) : LinearIndependent F u := by
  let _ := Fintype.ofFinite I
  have aux (s : Finset ↥(greedy F v key)) : LinearIndepOn F u s := by
    induction s using Finset.induction_on_max_value (fun i : ↥(greedy F v key) => key i.val) with
    | empty => simp
    | insert i s ni mx ih =>
      rw [Finset.coe_insert]
      apply ih.insert
      intro h
      apply i.prop
      apply ((a i).eq le_rfl).mpr
      rw [a.same]
      exact span_mono (Set.image_mono (fun j d =>
        (mx j d).lt_of_ne (fun e => ni ((Subtype.ext (inj e) : j = i) ▸
          (show j ∈ s from d))))) h
  simpa using aux univ

end Copy
end NR15.Flag.Ordered
