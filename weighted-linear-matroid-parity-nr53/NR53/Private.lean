import NR53.Extension

/-! W.2. A private row can disappear only with its own private pair.
This applies to all intermediate bases, not only completed phases. -/
set_option autoImplicit false
namespace NR53
open Finset Matrix Module
variable {F : Type} [Field F] {r p h : ℕ} {A : Mat F r p}
  {J : Selection p} {S : Selection r}

theorem Completed.spans (y : Completed A J S) :
    Submodule.span F (Set.range (augmented A J S)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hc := linearIndependent_iff_card_eq_finrank_span.mp y.1
  rw [Set.finrank,local_axes_card,y.2] at hc
  rw [finrank_pi,Fintype.card_fin]
  exact hc.symm

theorem Completed.row (y : Completed A J S) {x : Fin r} (hx : x ∉ S) :
    ∃ i ∈ J, ∃ b, A x (i,b) ≠ 0 := by
  by_contra! z
  let f : (Fin r → F) →ₗ[F] F := LinearMap.proj x
  have le : Submodule.span F (Set.range (augmented A J S)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    rcases i with ⟨j,b⟩ | j
    · exact z _ j.property b
    · have ne : x ≠ j.val := by rintro rfl; exact hx j.property
      change Pi.basisFun F (Fin r) j.val x = 0
      simp [ne]
  rw [y.spans] at le
  have : f (fun _ => 1) = 0 := le (Submodule.mem_top (x := fun _ => 1))
  exact one_ne_zero this

theorem Completed.no_duplicate (y : Completed A J S) {j : Fin p} {x : Fin r}
    (hj : j ∈ J) (b : Bool) (unit : A.col (j,b) = Pi.basisFun F (Fin r) x) :
    x ∉ S := by
  intro hx
  have eq : augmented A J S (.inl (⟨j,hj⟩,b)) = augmented A J S (.inr ⟨x,hx⟩) := unit
  cases y.1.injective eq

variable {D : Mat F (r+h+h) (p+h)}
structure Private (D : Mat F (r+h+h) (p+h)) : Prop where
  last : ∀ j : Fin h,
    D.col (Fin.natAdd p j,true) = Pi.basisFun F (Fin (r+h+h)) (Fin.natAdd (r+h) j)
  own : ∀ (j : Fin h) i b, D (Fin.natAdd (r+h) j) (i,b) ≠ 0 → i = Fin.natAdd p j

namespace Private
variable {K : Selection (p+h)} {T : Selection (r+h+h)}

theorem member (priv : Private D) (y : Completed D K T) (j : Fin h) :
    Fin.natAdd p j ∈ K ↔ Fin.natAdd (r+h) j ∉ T := by
  refine ⟨fun hj => y.no_duplicate hj true (priv.last j),fun h => ?_⟩
  obtain ⟨i,hi,b,e⟩ := y.row h
  rwa [priv.own j i b e] at hi

theorem all (priv : Private D) {Z : Selection h}
    (y : CompletePairs D (Extra.encode J Z)) : Z = univ := by
  apply eq_univ_of_forall
  intro j
  rw [← Extra.mem_last J Z,priv.member (full_iff_pairs.mpr y)]
  exact notMem_empty _

end Private
end NR53
