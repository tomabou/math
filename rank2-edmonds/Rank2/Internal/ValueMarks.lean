import Rank2.Gauss
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The numerical determinant variant of recursive elimination.  The extra index
tables map each pivot row and column to its one-based position in the actual
elimination order.  Zero denotes a nonpivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Matrix Elim

variable {I J U K : Type} {r s : ℕ} {f : Fin r ↪ I} {g : Fin r ↪ J}
    {u : Fin s ↪ U} {v : Fin s ↪ J}

structure Marks (f : Fin r ↪ I) (p : I → ℕ) : Prop where
  image : ∀ a, p (f a) = a.val + 1
  rest : ∀ i ∉ Set.range f, p i = 0

def shift (r x : ℕ) := if x = 0 then 0 else r+x

def along (r : ℕ) (p : I → ℕ) (q : U → ℕ) : I ⊕ U → ℕ :=
  Sum.elim p (fun i => shift r (q i))

def across (r : ℕ) (p q : J → ℕ) (j : J) : ℕ :=
  if q j = 0 then p j else r+q j

theorem Marks.along_map {p : I → ℕ} {q : U → ℕ} (hp : Marks f p) (hq : Marks u q) :
    Marks (rowMap f u) (along r p q) := by
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective a
    cases b <;> simp only [rowMap_inl,rowMap_inr] <;> simp [along,hp.image,hq.image,shift,add_assoc]
  · rintro (i|j) h
    · exact hp.rest i fun ⟨a,ha⟩ => h ⟨_,(rowMap_inl f u a).trans (congrArg Sum.inl ha)⟩
    · have hj : j ∉ Set.range u :=
        fun ⟨a,ha⟩ => h ⟨_,(rowMap_inr f u a).trans (congrArg Sum.inr ha)⟩
      simp [along,hq.rest j hj,shift]

theorem Marks.across_map {p q : J → ℕ} (hp : Marks g p) (hq : Marks v q)
    (h : ∀ a b, g a ≠ v b) : Marks (colMap g v h) (across r p q) := by
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective a
    cases b with
    | inl b =>
      have hb : g b ∉ Set.range v := fun ⟨a,ha⟩ => h b a ha.symm
      rw [colMap_inl]
      simp [across,hq.rest _ hb,hp.image]
    | inr b => rw [colMap_inr]; simp [across,hq.image,add_assoc]
  · intro j hj
    have h₁ : j ∉ Set.range g :=
      fun ⟨a,ha⟩ => hj ⟨_,(colMap_inl g v h a).trans ha⟩
    have h₂ : j ∉ Set.range v :=
      fun ⟨a,ha⟩ => hj ⟨_,(colMap_inr g v h a).trans ha⟩
    simp [across,hp.rest j h₁,hq.rest j h₂]

variable [Field K] [Fintype I] [Fintype J] [Fintype U]
    {A : Matrix I J K} {P : Matrix J I K} {B : Matrix U J K} {Q : Matrix J U K}

theorem determinant_join (ha : Pinned A P f g) (hb : Pinned (residual A P B) Q u v) :
    ((fromRows A B).submatrix (rowMap f u) (colMap g v (separate ha hb))).det =
    (A.submatrix f g).det * ((residual A P B).submatrix u v).det := by
  let _ : Invertible (A.submatrix f g) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr ha.det)
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := r) (n := s))]
  have hd :
      (((fromRows A B).submatrix (rowMap f u) (colMap g v (separate ha hb))).submatrix
        finSumFinEquiv finSumFinEquiv) = fromBlocks (A.submatrix f g) (A.submatrix f v)
          (B.submatrix u g) (B.submatrix u v) := by
    ext i j
    cases i <;> cases j <;> simp only [Matrix.submatrix_apply,rowMap_inl,rowMap_inr,colMap_inl,colMap_inr] <;> rfl
  rw [hd,Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, ha.inverse]
  have he : residual A P B = B - B.submatrix id g * P.submatrix g f * A.submatrix f id :=
    congrArg (B - ·) (ha.through B A)
  rw [he]
  congr 2

omit [Fintype J] in
theorem determinant_bound {h : Gauge K} {N b : ℕ} (ha : Small h (uBound N b) A)
    (hi : Fintype.card I ≤ N) (f : Fin r ↪ I) (g : Fin r ↪ J) :
    height h (A.submatrix f g).det ≤ vBound N b := by
  have hr := (Fintype.card_le_of_embedding f).trans hi
  obtain ⟨_,hd⟩ := (ha.submatrix f g).panel hr hr
  exact (hd.det hr).height_le.trans (by unfold vBound invH; omega)

end Rank2.Value
