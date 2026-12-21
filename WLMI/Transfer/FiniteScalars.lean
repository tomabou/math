import WLMI.Transfer.ScalarChange
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink

/-!
# Only finitely many field elements enter through the input

Their generated subfield is countable. This fact is used solely for
universe polymorphism of the proof. No subfield is computed at run time.
-/
noncomputable section
namespace WLMI.Scalar
open Cardinal

theorem restrict_input {K : Type u} [Field K] {r n : ℕ} (x : Input K r n) :
    ∃ (F : Type) (_ : Field F) (g : F →+* K) (y : Input F r n), convertInput g y = x := by
  let s := Set.range fun i : Fin r × Fin n => x.1 i.1 i.2
  let t := Set.range fun i : Fin r × Fin n => x.2.1 i.1 i.2
  let E := Subfield.closure (s ∪ t)
  have : Finite (s ∪ t : Set K) :=
    ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  have : Countable E := mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max (s ∪ t)).trans (max_le (lt_aleph0_of_finite _).le le_rfl)
  let e : Shrink.{0} E ≃+* E := Shrink.ringEquiv.{0} E
  let a (i : Fin r) (j : Fin n) : E :=
    ⟨x.1 i j,Subfield.subset_closure (Or.inl ⟨(i,j),rfl⟩)⟩
  let b (i : Fin r) (j : Fin n) : E :=
    ⟨x.2.1 i j,Subfield.subset_closure (Or.inr ⟨(i,j),rfl⟩)⟩
  refine ⟨Shrink.{0} E,inferInstance,E.subtype.comp e.toRingHom,
    (fun i j => e.symm (a i j),fun i j => e.symm (b i j),x.2.2),?_⟩
  refine Prod.ext (funext fun i => funext fun j => ?_)
    (Prod.ext (funext fun i => funext fun j => ?_) rfl)
  · exact congrArg E.subtype (e.apply_symm_apply (a i j))
  · exact congrArg E.subtype (e.apply_symm_apply (b i j))

end WLMI.Scalar
