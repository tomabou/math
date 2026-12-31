import NR53.UncutSpan
import NR53.UncutApply

/-! Existence and uniqueness of the full table for a fixed recorded basis. The inverse here specifies entries mathematically. It is not an operation of the algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

namespace Uncut

theorem seed (root : Fin n → Fin n) (h : Fin n → Pile F)
    (f : ∀ i, root (root i) = root i) (b : ∀ i, (h i).2.1 = 0)
    (z : ∀ i k, root i = root k → A i k = 0) :
    Uncut A root h root A A LinearMap.id := by
  refine ⟨View.seed root h f b z,Function.injective_id,?_⟩
  intro i k;rw [LinearMap.id_apply,LinearMap.id_apply,axis_dot]
  exact (dot_axis _ _).symm

end Uncut

end NR53.Phys
