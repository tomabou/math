module

public import Delta.Halve
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic.Abel

/-! A shift-ordered column profile. L contains the selected coordinate
functionals, extended by zero on the unselected rows. -/
@[expose] public section

namespace Delta
open Matrix Finset Sum
noncomputable section

variable {F I J K U : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K]
  [Fintype U] [DecidableEq J] [DecidableEq K] [DecidableEq U]

structure Profile (D : Matrix I J F) (s : J → ℕ) (P : Finset J) (L : Matrix J I F) : Prop where
  project : D * L * D = D
  spare : ∀ i ∉ P, ∀ j, L i j = 0
  unit : ∀ j ∈ P, ∀ i, (L * D) i j = (1 : Matrix J J F) i j
  order : ∀ i j, s j < s i → (L * D) i j = 0

namespace Profile
variable {A : Matrix I J F} {B : Matrix I K F} {s : J → ℕ} {t : K → ℕ}
    {P : Finset J} {Q : Finset K} {L : Matrix J I F} {M : Matrix K I F}

theorem card_le (h : Profile A s P L) : P.card ≤ Fintype.card I := by
  let C := L.submatrix (fun i : P => i.val) id
  let D := A.submatrix id (fun i : P => i.val)
  have he : C * D = 1 := by
    ext i j
    change (L * A) i.val j.val = _
    rw [h.unit _ j.property]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  have hh := (rank_mul_le_left C D).trans (rank_le_card_width C)
  rwa [he, rank_one, Fintype.card_coe] at hh

theorem reindex {Q' : Finset U} {M' : Matrix U I F} (e : U ≃ J) (h : Profile (A.submatrix id e) (s ∘ e) Q' M') :
    Profile A s (Q'.map e.toEmbedding) (M'.submatrix e.symm id) := by
  have he : M'.submatrix e.symm id * A =
      (M' * A.submatrix id e).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, Equiv.apply_symm_apply]
  constructor
  · rw [Matrix.mul_assoc, he]
    have h' := congrArg (fun D : Matrix I U F => D.submatrix id e.symm) h.project
    rw [Matrix.mul_assoc, submatrix_mul _ _ id e.symm _ e.symm.bijective] at h'
    simp only [submatrix_submatrix, Function.id_comp,
      Equiv.self_comp_symm, submatrix_id_id] at h'
    exact h'
  · intro i hi j
    apply h.spare (e.symm i) _ j
    intro hx
    exact hi (mem_map.mpr ⟨_,hx,e.apply_symm_apply i⟩)
  · intro j hj i
    rw [he, submatrix_apply]
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
    change (M' * A.submatrix id e) _ (e.symm (e k)) = (1 : Matrix J J F) _ (e k)
    rw [e.symm_apply_apply, h.unit _ hk]
    simp only [Matrix.one_apply, Equiv.symm_apply_eq]
  · intro i j hij
    rw [he, submatrix_apply]
    apply h.order
    simpa using hij

theorem zero (s : J → ℕ) : Profile (0 : Matrix I J F) s ∅ 0 := by
  constructor <;> simp

/-- Projection onto the residual rows on the right. -/
def below (A : Matrix I J F) (L : Matrix J I F) (M : Matrix K I F) := M - M*A*L

def stitch (A : Matrix I J F) (B : Matrix I K F) (L : Matrix J I F) (M : Matrix K I F) :=
  fromRows (L - L*B*below A L M) (below A L M)

theorem merge (h : Profile A s P L) (g : Profile (B - A*(L*B)) t Q M)
    (hs : ∀ i j, s i ≤ t j) :
    Profile (fromCols A B) (Sum.elim s t) (P.disjSum Q) (stitch A B L M) := by
  let C := B - A*(L*B)
  let D := below A L M
  let T := L - L*B*D
  have da : D*A = 0 := by
    unfold D below
    rw [Matrix.sub_mul, Matrix.mul_assoc M A L, Matrix.mul_assoc M,
      h.project, sub_self]
  have db : D*B = M*C := by
    unfold D below C
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have ta : T*A = L*A := by
    unfold T
    rw [Matrix.sub_mul, Matrix.mul_assoc (L*B), da, Matrix.mul_zero, sub_zero]
  have tb : T*B = L*B - L*B*(M*C) := by
    unfold T
    rw [Matrix.sub_mul, Matrix.mul_assoc (L*B), db]
  have ge : C*M*C = C := g.project
  have right : (A*T + B*D)*B = B := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc B, tb, db, Matrix.mul_sub,
      ← Matrix.mul_assoc A (L*B)]
    rw [show A * (L*B) = B-C by unfold C; abel]
    rw [Matrix.sub_mul, ← Matrix.mul_assoc C, ge]
    abel
  have left : (A*T + B*D)*A = A := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc B, da, Matrix.mul_zero, add_zero,
      ta, ← Matrix.mul_assoc, h.project]
  have hd (i : K) (hi : i ∉ Q) (j : I) : D i j = 0 := by
    simp [D, below, Matrix.mul_apply, g.spare _ hi]
  change Profile (fromCols A B) _ _ (fromRows T D)
  constructor
  · rw [fromCols_mul_fromRows, mul_fromCols, left, right]
  · rintro (i|i) hi j
    · have hn := mt inl_mem_disjSum.mpr hi
      simp [T, Matrix.mul_apply, h.spare _ hn]
    · exact hd i (mt inr_mem_disjSum.mpr hi) j
  · intro j hj i
    rw [fromRows_mul_fromCols, ta, tb, da, db]
    cases j with
    | inl j =>
      have hp := inl_mem_disjSum.mp hj
      cases i <;> simp [h.unit _ hp, Matrix.one_apply]
    | inr j =>
      have hp := inr_mem_disjSum.mp hj
      cases i with
      | inl i =>
        rw [fromBlocks_apply₁₂, Matrix.sub_apply]
        have he : (L*B * (M*C)) i j = (L*B) i j := by
          have hg : ∀ u, (M*C) u j = (1 : Matrix K K F) u j := g.unit _ hp
          rw [Matrix.mul_apply]
          simp [hg, Matrix.one_apply]
        simp [he]
      | inr i =>
        rw [fromBlocks_apply₂₂, g.unit _ hp]
        simp [Matrix.one_apply]
  · rintro (i|i) (j|j) hij <;> rw [fromRows_mul_fromCols, ta, tb, da, db]
    · exact h.order _ _ hij
    · exact False.elim ((hs i j).not_gt hij)
    · rfl
    · exact g.order _ _ hij

end Profile
end
end Delta
