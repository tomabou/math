import NR53.Projector

/-! The restriction of a simultaneous elimination to its retained
coordinates is onto. Its kernel lies in the span of the removed pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Matrix Finset CrossInverse
variable {F : Type} [Field F] {r e n : ℕ} {D : Prices r e}
  {K B : Matrix (Fin r) (Fin r) F} {P : Selection r}

structure Labels (P : Selection r) (f : Fin n → Fin r) : Prop where
  inj : Function.Injective f
  range : ∀ x, x ∈ P ↔ ∃ i, f i = x

namespace Labels
variable {f : Fin n → Fin r}

theorem member (h : Labels P f) (i : Fin n) : f i ∈ P := (h.range _).mpr ⟨i,rfl⟩

theorem image (h : Labels P f) : univ.image f = P := by
  ext x
  simp [h.range x]

theorem card (h : Labels P f) : P.card = n := by
  rw [← h.image,card_image_of_injective _ h.inj,card_univ,Fintype.card_fin]

theorem sum (h : Labels P f) {G : Type} [AddCommMonoid G] (w : Fin r → G) :
    ∑ i, w (f i) = ∑ x ∈ P, w x := by
  rw [← h.image,Finset.sum_image h.inj.injOn]

end Labels

def squeeze (D : Prices r e) (K B : Matrix (Fin r) (Fin r) F) (f : Fin n → Fin r) :
    (Fin r → F) →ₗ[F] (Fin n → F) :=
  (LinearMap.funLeft F F f).comp (D.project K B).mulVecLin

namespace Prices.located
variable (a : D.located K) (b : CrossInverse (D.face K) B)
  {f : Fin n → Fin r} (labels : Labels (retained B) f)
include a b labels

theorem onto : Function.Surjective (squeeze D K B f) := by
  intro v
  let u := fun x => ∑ i, if f i = x then v i else 0
  have t (i) : u (f i) = v i := by simp [u,labels.inj.eq_iff]
  have z : ∀ j ∈ used Bᵀ, u j = 0 := by
    intro j hj
    apply sum_eq_zero
    intro i _
    exact ite_eq_right (fun (h : f i = j) => (mem_sdiff.mp (labels.member i)).2
      (mem_union_right _ (h.symm ▸ hj)))
  refine ⟨u,?_⟩
  funext i
  change (D.project K B *ᵥ u) (f i) = v i
  rw [a.fixes b z,t]

theorem kernel_le {V : Submodule F (Fin r → F)}
    (cols : ∀ i ∈ used B, K.col i ∈ V)
    (units : ∀ i ∈ used B, Pi.basisFun F (Fin r) i ∈ V) :
    LinearMap.ker (squeeze D K B f) ≤ V := by
  intro u hu
  have q : squeeze D K B f u = 0 := LinearMap.mem_ker.mp hu
  let y := D.project K B *ᵥ u
  have zero (x) (hx : x ∉ used B) : y x = 0 := by
    by_cases h : x ∈ used Bᵀ
    · simp [y,mulVec,dotProduct,Prices.located.row_zero b h]
    · obtain ⟨i,rfl⟩ := (labels.range x).mp (mem_sdiff.mpr
        ⟨mem_univ _,fun t => (mem_union.mp t).elim hx h⟩)
      exact congrFun q i
  have small : y ∈ V := by
    have eq : y = ∑ i : ↥(used B), y i.val • singleColumn F (used B) i := by
      funext x
      rw [unit_component]
      split <;> [rfl; exact zero x (by assumption)]
    rw [eq]
    exact V.sum_mem fun i _ => V.smul_mem _ (units _ i.property)
  let w := B *ᵥ ((D.lift K B)⁻¹ *ᵥ u)
  have key : K *ᵥ w ∈ V := by
    have eq : K *ᵥ w = ∑ i, w i • K.col i := by
      funext x
      simp [mulVec,dotProduct,Finset.sum_apply,smul_eq_mul,mul_comm,Matrix.col]
    rw [eq]
    apply V.sum_mem
    intro i _
    by_cases hi : i ∈ used B
    · exact V.smul_mem _ (cols i hi)
    · have z (j) : B i j = 0 := by
        by_contra e
        exact hi (mem.mpr ⟨j,e⟩)
      have e : w i = 0 := by simp only [w,mulVec,dotProduct,z,zero_mul,sum_const_zero]
      rw [e,zero_smul]; exact V.zero_mem
  have eq : u = y + K *ᵥ w := by
    unfold y w
    rw [a.subtract b,Matrix.sub_mulVec,one_mulVec,mulVec_mulVec,mulVec_mulVec,sub_add_cancel]
  exact eq.symm ▸ V.add_mem small key

end Prices.located
end NR53
