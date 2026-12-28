import GMP.Refresh.Identity

/-!
# Nondegeneracy of the principal submatrix follows from a pivot

A null vector of the principal submatrix would produce a zero
input for the new dictionary, forcing its output to vanish too.
-/

namespace GMP.Refresh

open GMP.Graphic Matrix Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {K L : Mat V V} {U : Finset V}

theorem Swaps.regular (swap : Swaps K L U) : (block K U).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro u v eq
  have h : restrict U (K *ᵥ inject U u) = restrict U (K *ᵥ inject U v) := by
    rwa [multiply_inject,multiply_inject]
  have same : mix U (inject U u) (K *ᵥ inject U u) =
      mix U (inject U v) (K *ᵥ inject U v) := by
    funext x
    by_cases hx : x ∈ U
    · rw [mix,mix,ite_eq_left hx,ite_eq_left hx]
      exact congrFun h ⟨x,hx⟩
    simp [mix,inject,hx]
  have out := congrArg (fun y => L *ᵥ y) same
  rw [swap,swap] at out
  funext i
  simpa only [mix,inject,ite_eq_left i.property,dite_eq_left i.property] using
    congrFun out i.val

end GMP.Refresh
