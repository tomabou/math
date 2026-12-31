import Rank2.Large.Chart
import Rank2.InverseHeight

/-! Coordinate frames and the exact matrix of a residual projection.
The witness basis in this file is used for identities and height bounds,
not as a computational instruction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Submodule Module Finset
variable {E K : Type} [Field K] [Fintype E] [DecidableEq E]
  {P : Matrix E E K} {J : Finset E} {V : Submodule K (E → K)}

def axes (K : Type) [Field K] (J : Finset E) : Matrix J E K :=
  (1 : Matrix E E K).submatrix (↑) id

theorem axes_vec (J : Finset E) (x : E → K) (j : J) :
    (axes K J *ᵥ x) j = x j := by
  change ((1 : Matrix E E K) *ᵥ x) j = _
  rw [Matrix.one_mulVec]

theorem axes_mul {I : Type} (J : Finset E) (B : Matrix E I K) :
    axes K J * B = B.submatrix (↑) id := by
  simpa only [axes,Matrix.submatrix_id_id,Matrix.one_mul] using
    (Matrix.submatrix_mul 1 B ((↑) : J → E) id id Function.bijective_id).symm

theorem axes_transpose (J : Finset E) :
    axes K J * (axes K J)ᵀ = 1 := by
  rw [axes_mul]
  ext i j
  by_cases he : i = j
  · subst i; simp [axes,Matrix.one_apply]
  · have hn : j.val ≠ i.val := fun e => he (Subtype.ext e.symm)
    simp only [axes,Matrix.submatrix_apply,Matrix.transpose_apply,id_eq,Matrix.one_apply,
      he,hn,↓reduceIte]

theorem zero_on (J : Finset E) (x : E → K) :
    axes K J *ᵥ x = 0 ↔ ∀ j ∈ J, x j = 0 := by
  constructor
  · intro h j hj; exact (axes_vec J x ⟨j,hj⟩).symm.trans (congrFun h ⟨j,hj⟩)
  · intro h; exact funext fun j => (axes_vec J x j).trans (h j j.2)

theorem Seen.dim (h : Seen J V) : finrank K V ≤ J.card := by
  let f := (axes K J).mulVecLin
  have hk : V ⊓ LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot _).mpr (h x hx.1 ((zero_on J x).mp hx.2))
  have hd := dim_map f V
  rw [hk,finrank_bot,Nat.add_zero] at hd
  rw [← hd]
  have hx := (V.map f).finrank_le
  simpa using hx

theorem Chart.surj (h : Chart P J V) :
    V.map (axes K J).mulVecLin = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let x := (axes K J)ᵀ *ᵥ y
  have he : axes K J *ᵥ x = y := by
    unfold x; rw [Matrix.mulVec_mulVec,axes_transpose,Matrix.one_mulVec]
  refine ⟨_,h.carry x,?_⟩
  rw [mulVecLin_apply,Matrix.mulVec_sub,he,(zero_on J _).mpr (h.clear x),sub_zero]

theorem Chart.dim (h : Chart P J V) : finrank K V = J.card := by
  have hd := dim_map (axes K J).mulVecLin V
  rw [h.surj] at hd
  have hu := h.seen.dim
  simp at hd
  omega

theorem Chart.equal (h : Chart P J V) {Q : Matrix E E K}
    (k : Chart Q J V) : P = Q := by
  apply Matrix.ext_of_mulVec_single
  intro i
  have hp := h.absorb k le_rfl (Pi.single i 1)
  rw [k.fixes _ (h.clear _)] at hp
  exact hp

omit [Fintype E] [DecidableEq E] in
theorem range_le {I : Type} [Fintype I] {B : Matrix E I K}
    (h : ∀ i, B.col i ∈ V) : B.mulVecLin.range ≤ V := by
  rw [Matrix.range_mulVecLin,span_le]
  rintro _ ⟨i,rfl⟩
  exact h i

theorem Chart.formula (h : Chart P J V) {B : Matrix E J K}
    (hb : ∀ i, B.col i ∈ V) (hi : IsUnit (axes K J * B)) :
    P = 1 - B * (axes K J * B)⁻¹ * axes K J := by
  have hi' := (Matrix.isUnit_iff_isUnit_det _).mp hi
  apply Matrix.ext_of_mulVec_single
  intro i
  let y : E → K := Pi.single i 1
  let z := B *ᵥ (axes K J * B)⁻¹ *ᵥ axes K J *ᵥ y
  have hz : z ∈ V := range_le hb ⟨_,rfl⟩
  have he : axes K J *ᵥ (y-z) = 0 := by
    unfold z
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec _ _ B,Matrix.mulVec_mulVec _ _ _,
      Matrix.mul_nonsing_inv _ hi',Matrix.one_mulVec,sub_self]
  have hv := h.fixes _ ((zero_on J _).mp he)
  rw [mulVec_sub,h.kills _ hz,sub_zero] at hv
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact hv

end Rank2.Large
