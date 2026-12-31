import Rank2.Schur

/-! Every active matrix is a Schur complement of an array of original
entries, possibly with repeated rows or columns and zero padding. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Matrix

variable {I J U V K : Type} [Field K] {g : Gauge K} {N b : ℕ} {A : Matrix I J K}

def Small (g : Gauge K) (b : ℕ) (A : Matrix I J K) : Prop :=
  ∀ i j, height g (A i j) ≤ b

theorem Small.mono (ha : Small g b A) {c : ℕ} (h : b ≤ c) : Small g c A :=
  fun i j => (ha i j).trans h

theorem Small.submatrix (ha : Small g b A) (f : U → I) (q : V → J) :
    Small g b (A.submatrix f q) := fun _ _ => ha _ _

theorem Small.transpose (ha : Small g b A) : Small g b Aᵀ := fun i j => ha j i

theorem Small.rows (ha : Small g b A) {B : Matrix U J K} (hb : Small g b B) :
    Small g b (fromRows A B) := by
  rintro (i|i) j
  · exact ha i j
  · exact hb i j

theorem Small.cols (ha : Small g b A) {B : Matrix I V K} (hb : Small g b B) :
    Small g b (fromCols A B) := by
  rintro i (j|j)
  · exact ha i j
  · exact hb i j

theorem Small.blocks (ha : Small g b A) {B : Matrix I V K} (hb : Small g b B)
    {C : Matrix U J K} (hc : Small g b C) {D : Matrix U V K} (hd : Small g b D) :
    Small g b (fromBlocks A B C D) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.cols hb).rows (hc.cols hd)

namespace Elim
variable [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def Origin (g : Gauge K) (N b : ℕ) (A : Matrix I J K) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
    (X : Matrix T T K) (Y : Matrix T J K) (Z : Matrix I T K) (D : Matrix I J K),
    Fintype.card T + Fintype.card I + Fintype.card J ≤ N ∧ X.det ≠ 0 ∧
    Small g b X ∧ Small g b Y ∧ Small g b Z ∧ Small g b D ∧
    A = schur X Y Z D

theorem Origin.init (hn : Fintype.card I + Fintype.card J ≤ N) (ha : Small g b A) :
    Origin g N b A := by
  refine ⟨Fin 0,inferInstance,inferInstance,0,0,0,A,by simpa using hn,?_,
    (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
    (fun _ j => Fin.elim0 j),ha,by simp [schur]⟩
  simp [Matrix.det_isEmpty]

theorem Origin.dims (ha : Origin g N b A) : Fintype.card I + Fintype.card J ≤ N := by
  obtain ⟨_,_,_,_,_,_,_,hn,_⟩ := ha
  omega

theorem Origin.transpose (ha : Origin g N b A) : Origin g N b Aᵀ := by
  obtain ⟨T,ft,dt,X,Y,Z,D,hn,hx,hX,hY,hZ,hD,rfl⟩ := ha
  exact ⟨T,ft,dt,Xᵀ,Zᵀ,Yᵀ,Dᵀ,by omega,by simpa using hx,hX.transpose,hZ.transpose,
    hY.transpose,hD.transpose,schur_transpose _ _ _ _⟩

theorem Origin.submatrix (ha : Origin g N b A) (f : U → I) (q : V → J)
    (hu : Fintype.card U ≤ Fintype.card I) (hv : Fintype.card V ≤ Fintype.card J) :
    Origin g N b (A.submatrix f q) := by
  obtain ⟨T,ft,dt,X,Y,Z,D,hn,hx,hX,hY,hZ,hD,rfl⟩ := ha
  exact ⟨T,ft,dt,X,_,_,_,by omega,hx,hX,hY.submatrix id q,hZ.submatrix f id,
    hD.submatrix f q,schur_sub _ _ _ _ _ _⟩

theorem Origin.top {M : Matrix (I ⊕ U) J K} (h : Origin g N b M) :
    Origin g N b M.toRows₁ :=
  h.submatrix Sum.inl id (by simp) le_rfl

theorem Origin.bottom {M : Matrix (I ⊕ U) J K} (h : Origin g N b M) :
    Origin g N b M.toRows₂ :=
  h.submatrix Sum.inr id (by simp) le_rfl

theorem Origin.next {M : Matrix (I ⊕ U) J K} {P : Matrix J I K} {r : ℕ}
    (h : Origin g N b M) (hp : Pivot M.toRows₁ r P) :
    Origin g N b (residual M.toRows₁ P M.toRows₂) := by
  obtain ⟨T,ft,dt,X,Y,Z,D,hn,hx,hX,hY,hZ,hD,he⟩ := h
  obtain ⟨f,q,hp⟩ := hp
  let i : Fin r → I ⊕ U := Sum.inl ∘ f
  let l : U → I ⊕ U := Sum.inr
  let F := Y.submatrix id q
  let G := Z.submatrix i id
  let H := D.submatrix i q
  let B := D.submatrix i id
  let C := D.submatrix l q
  let W := Z.submatrix l id
  let E := D.submatrix l id
  have hd : M.toRows₁.submatrix f q = schur X F G H := by
    change M.submatrix i q = _
    rw [he,schur_sub]
  have hsub : (schur X F G H).det ≠ 0 := hd ▸ hp.det
  have hi : r ≤ Fintype.card I := by simpa using Fintype.card_le_of_embedding f
  rw [Fintype.card_sum] at hn
  refine ⟨T ⊕ Fin r, inferInstance, inferInstance, fromBlocks X F G H, fromRows Y B,
    fromCols W C, E, by rw [Fintype.card_sum,Fintype.card_fin]; omega, block_det hx hsub,
    hX.blocks (hY.submatrix _ _) (hZ.submatrix _ _) (hD.submatrix _ _),
    hY.rows (hD.submatrix _ _), (hZ.submatrix _ _).cols (hD.submatrix _ _),
    hD.submatrix _ _, ?_⟩
  rw [residual, hp.through, ← hp.inverse, hd, nested hx hsub]
  have hl : M.toRows₂ = schur X Y W E := by
    change M.submatrix l id = _
    rw [he,schur_sub]
    rfl
  have ht : M.toRows₂.submatrix id q = schur X F W C := by
    change M.submatrix l q = _
    rw [he,schur_sub]
  have hb : M.toRows₁.submatrix f id = schur X Y G B := by
    change M.submatrix i id = _
    rw [he,schur_sub]
    rfl
  rw [ht,hb,hl]
  rfl

end Elim
end Rank2
