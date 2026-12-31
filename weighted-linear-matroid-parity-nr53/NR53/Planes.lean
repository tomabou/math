import NR53.Private

/-! W.1. Full-basis correspondence under the quotient. A restriction to
an individual pair is expressed by equality of its two column spans.
This formulation permits any invertible within-pair change, in all
characteristics, and is stable under composing quotient maps. -/
set_option autoImplicit false
namespace NR53
open Finset Matrix Module
variable {F : Type} [Field F] {r p h : ℕ} {A : Mat F r p}
  {D : Mat F (r+h+h) (p+h)} {J : Selection p}

def space (A : Mat F r p) (J : Selection p) :=
  Submodule.span F (Set.range (selected A J).col)

def plane (A : Mat F r p) (j : Fin p) :=
  Submodule.span F (Set.range fun b : Bool => A.col (j,b))

theorem space_le {V : Submodule F (Fin r → F)} :
    space A J ≤ V ↔ ∀ i ∈ J, plane A i ≤ V := by
  simp only [space,plane,Submodule.span_le,Set.range_subset_iff]
  constructor
  · exact fun a i hi b => a (⟨i,hi⟩,b)
  · exact fun a j => a _ j.1.property j.2

theorem plane_le {i : Fin p} (hi : i ∈ J) : plane A i ≤ space A J :=
  space_le.mp le_rfl i hi

theorem space_top : CompletePairs A J ↔ space A J = ⊤ ∧ 2*J.card = r := by
  rw [CompletePairs,Free,Matrix.rank_eq_finrank_span_cols]
  change finrank F (space A J) = _ ∧ _ ↔ _
  constructor
  · rintro ⟨e,f⟩
    exact ⟨Submodule.eq_top_of_finrank_eq (by rw [e,f,finrank_pi,Fintype.card_fin]),f⟩
  · rintro ⟨e,f⟩
    rw [e,finrank_top,finrank_pi,Fintype.card_fin]
    exact ⟨f.symm,f⟩

theorem space_extra {Z : Selection h} {V : Submodule F (Fin (r+h+h) → F)} :
    space D (Extra.encode J Z) ≤ V ↔
      (∀ i ∈ J, plane D (Fin.castAdd h i) ≤ V) ∧
      (∀ j ∈ Z, plane D (Fin.natAdd p j) ≤ V) := by
  rw [space_le]
  constructor
  · intro a
    exact ⟨fun i hi => a _ ((Extra.mem_first _ _ _).mpr hi),
      fun j hj => a _ ((Extra.mem_last _ _ _).mpr hj)⟩
  · rintro ⟨a,b⟩ i hi
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := p) (n := h)).surjective i
    rcases j with j|j
    · exact a j ((Extra.mem_first _ _ _).mp hi)
    · exact b j ((Extra.mem_last _ _ _).mp hi)

abbrev QuotientMap (F : Type) [Field F] (r h : ℕ) :=
  (Fin (r+h+h) → F) →ₗ[F] (Fin r → F)

namespace Lifted
variable {T : QuotientMap F r h}

end Lifted
end NR53
