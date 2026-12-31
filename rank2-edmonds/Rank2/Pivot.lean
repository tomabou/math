import Rank2.Arrays
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# A rank certificate returned by elimination

The array P is the inverse of an actual nonsingular submatrix, extended
by zero to the other positions. The selected row and column embeddings
are mathematical witnesses. They can also be read off from P.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim
open Matrix

variable {I J U V K : Type} [Field K] {r : ℕ}

/-- The first two equalities restrict the support. The last two certify
the selected minor and the absence of any rank outside it. -/
structure Pinned [Fintype I] [Fintype J] (A : Matrix I J K) (P : Matrix J I K)
    (f : Fin r ↪ I) (g : Fin r ↪ J) : Prop where
  offRow : ∀ j ∉ Set.range g, ∀ i, P j i = 0
  offCol : ∀ i ∉ Set.range f, ∀ j, P j i = 0
  onRows : (A * P).submatrix f f = 1
  exact : A * P * A = A

def Pivot [Fintype I] [Fintype J] (A : Matrix I J K) (r : ℕ) (P : Matrix J I K) : Prop :=
  ∃ (f : Fin r ↪ I) (g : Fin r ↪ J), Pinned A P f g

variable [Fintype I] [Fintype J]
  {A : Matrix I J K} {P : Matrix J I K} {f : Fin r ↪ I} {g : Fin r ↪ J}

omit [Fintype J] in
theorem restrict_product [Fintype U] {B : Matrix V U K} {C : Matrix U J K}
    (u : Fin r ↪ U)
    (h : ∀ k ∉ Set.range u, ∀ i j, B i k * C k j = 0) :
    B.submatrix id u * C.submatrix u id = B*C := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Fintype.sum_of_injective u u.injective _ _ (fun k hk => h k hk i j) (fun k => rfl)

theorem Pinned.through (h : Pinned A P f g) (B : Matrix U J K) (C : Matrix I V K) :
    B * P * C = B.submatrix id g * P.submatrix g f * C.submatrix f id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  symm
  apply Fintype.sum_of_injective f f.injective
  · intro a ha
    simp [h.offCol a ha]
  · intro a
    congr 1
    apply Fintype.sum_of_injective g g.injective
    · intro b hb
      simp [h.offRow b hb]
    · intro b
      rfl

theorem Pinned.left (h : Pinned A P f g) :
    A.submatrix f g * P.submatrix g f = 1 := by
  rw [← h.onRows]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_of_injective g g.injective _ _
    (fun b hb => by simp [h.offRow b hb]) (fun _ => rfl)

theorem Pinned.det (h : Pinned A P f g) : (A.submatrix f g).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse h.left

theorem Pinned.inverse (h : Pinned A P f g) :
    (A.submatrix f g)⁻¹ = P.submatrix g f :=
  Matrix.inv_eq_right_inv h.left

theorem Pinned.right (h : Pinned A P f g) :
    P.submatrix g f * A.submatrix f g = 1 := by
  rw [← h.inverse]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det)

theorem Pinned.onCols (h : Pinned A P f g) : (P*A).submatrix g g = 1 := by
  rw [← h.right]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  symm
  exact Fintype.sum_of_injective f f.injective _ _
    (fun a ha => by simp [h.offCol a ha]) (fun _ => rfl)

theorem Pinned.transpose (h : Pinned A P f g) : Pinned Aᵀ Pᵀ g f := by
  refine ⟨h.offCol,h.offRow,?_,?_⟩
  · have he := congrArg Matrix.transpose h.onCols
    simpa [Matrix.transpose_submatrix] using he
  · simpa [Matrix.mul_assoc] using congrArg Matrix.transpose h.exact

theorem Pivot.transpose (h : Pivot A r P) : Pivot Aᵀ r Pᵀ := by
  obtain ⟨f,g,hfg⟩ := h
  exact ⟨g,f,hfg.transpose⟩

theorem Pinned.rank (h : Pinned A P f g) : A.rank = r := by
  refine Nat.le_antisymm ?_ (minor_le (A := A) (i := f) (j := g) h.det)
  have he := (h.through A A).symm.trans h.exact
  calc
    _ = (A.submatrix id g * P.submatrix g f * A.submatrix f id).rank := congrArg Matrix.rank he.symm
    _ ≤ (A.submatrix f id).rank := Matrix.rank_mul_le_right _ _
    _ ≤ r := by simpa using Matrix.rank_le_card_height (A.submatrix f id)

theorem Pivot.rank (h : Pivot A r P) : A.rank = r := by
  obtain ⟨_,_,h'⟩ := h
  exact h'.rank

theorem Pivot.exact (h : Pivot A r P) : A * P * A = A := by
  obtain ⟨_,_,h'⟩ := h
  exact h'.exact

theorem Pinned.onRow (h : Pinned A P f g) [DecidableEq I] (a : Fin r) (i : I) :
    (A*P) (f a) i = (1 : Matrix I I K) (f a) i := by
  by_cases hi : i ∈ Set.range f
  · obtain ⟨b,rfl⟩ := hi
    have he : (A*P) (f a) (f b) = (1 : Matrix (Fin r) (Fin r) K) a b :=
      congrArg (fun M => M a b) h.onRows
    simp [he, Matrix.one_apply]
  · have ha : f a ≠ i := fun e => hi ⟨_,e⟩
    simp [ha, Matrix.mul_apply, h.offCol i hi]

theorem Pinned.row_mul (h : Pinned A P f g) (a : Fin r) (B : Matrix I U K) (u : U) :
    ((A*P)*B) (f a) u = B (f a) u := by
  classical
  rw [Matrix.mul_apply]
  simp [h.onRow a, Matrix.one_apply]

theorem Pinned.col_mul (h : Pinned A P f g) (b : Fin r) (B : Matrix U J K) (u : U) :
    (B*(P*A)) u (g b) = B u (g b) := by
  change (B*(P*A))ᵀ (g b) u = Bᵀ (g b) u
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  exact h.transpose.row_mul b Bᵀ u

end Rank2.Elim
