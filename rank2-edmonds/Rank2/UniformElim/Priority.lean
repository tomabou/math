import Rank2.UniformElim.Ordinal
import Mathlib.Tactic.Abel

/-! Lexicographic pivot preference. Both coordinate projectors are
triangular in the original ordinal order. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM Matrix

variable {h w n r : ℕ} {K : Type} [Field K]

structure Priority (M : Matrix (Fin h) (Fin w) K) (P : Matrix (Fin w) (Fin h) K) : Prop where
  rows : ∀ i j, i < j → (M*P) i j = 0
  cols : ∀ i j, j < i → (P*M) i j = 0

theorem Priority.transpose {M : Matrix (Fin h) (Fin w) K} {P : Matrix (Fin w) (Fin h) K}
    (hp : Priority M P) : Priority Mᵀ Pᵀ := by
  constructor
  · intro i j e
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]
    exact hp.cols j i e
  · intro i j e
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]
    exact hp.rows j i e

theorem right_pad (M : Matrix (Fin h) (Fin w) K) (u : Fin h ↪ Fin n) (v : Fin w ↪ Fin n)
    (P : Matrix (Fin n) (Fin n) K) :
    P.submatrix v u * M = (P * MM.pad u v M).submatrix v v := by
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply]
  apply Fintype.sum_of_injective u u.injective
  · intro a ha
    simp [MM.pad,MM.slot_out _ _ _ ha]
  · intro a
    simp

theorem Priority.trim {M : Matrix (Fin h) (Fin w) K} {P : Matrix (Fin n) (Fin n) K}
    {hi : h ≤ n} {hj : w ≤ n}
    (hp : Priority (MM.pad (inclusion hi) (inclusion hj) M) P) :
    Priority M (P.submatrix (inclusion hj) (inclusion hi)) := by
  constructor
  · intro i j e
    rw [Elim.mul_pad]
    exact hp.rows (inclusion hi i) (inclusion hi j) e
  · intro i j e
    rw [right_pad]
    exact hp.cols (inclusion hj i) (inclusion hj j) e

theorem merge_projector (A B : Matrix (Fin h) (Fin w) K)
    (P Q : Matrix (Fin w) (Fin h) K) :
    Elim.merge A P B Q * fromRows A B =
      P*A + Q * Elim.residual A P B - P*A*(Q * Elim.residual A P B) := by
  have he : Elim.merge A P B Q * fromRows A B =
      P*A + Elim.liftRight A P Q * Elim.residual A P B := by
    rw [Elim.merge, fromCols_mul_fromRows, Matrix.sub_mul, Elim.residual, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  rw [he, Elim.liftRight, Matrix.sub_mul]
  simp only [Matrix.mul_assoc, add_sub_assoc]

theorem stacked {A B : Matrix (Fin h) (Fin w) K} {P Q : Matrix (Fin w) (Fin h) K}
    (ha : Elim.Pivot A r P) (hp : Priority A P) (hq : Priority (Elim.residual A P B) Q) :
    Priority ((fromRows A B).submatrix finSumFinEquiv.symm id)
      (append (Elim.merge A P B Q)) := by
  constructor
  · intro i j e
    have he : (fromRows A B).submatrix finSumFinEquiv.symm id * append (Elim.merge A P B Q) =
        (fromRows A B * Elim.merge A P B Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl (Fin w)) _
    rw [he, Elim.merge_mul ha.exact]
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        rw [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_castAdd]
        exact hp.rows i j e
      | right j =>
        rw [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd]
        rfl
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        change h+i.val < j.val at e
        omega
      | right j =>
        rw [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
          finSumFinEquiv_symm_apply_natAdd]
        change h+i.val < h+j.val at e
        exact hq.rows i j (Nat.lt_of_add_lt_add_left e)
  · intro i j e
    rw [append, Matrix.submatrix_mul_equiv, merge_projector, Matrix.submatrix_apply, id_eq,
      id_eq, Matrix.sub_apply, Matrix.add_apply, hp.cols _ _ e, hq.cols _ _ e]
    have ht : (P*A * (Q * Elim.residual A P B)) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l < i
      · rw [hp.cols _ _ hl, zero_mul]
      · rw [hq.cols _ _ (show j < l by omega), mul_zero]
    rw [ht, add_zero, sub_zero]

theorem Priority.merge {M : Matrix (Fin (h+h)) (Fin w) K} {P Q : Matrix (Fin w) (Fin h) K}
    (hp : Priority (halves M).toRows₁ P)
    (hq : Priority (Elim.residual (halves M).toRows₁ P (halves M).toRows₂) Q)
    (ha : Elim.Pivot (halves M).toRows₁ r P) :
    Priority M (append (Elim.merge (halves M).toRows₁ P (halves M).toRows₂ Q)) := by
  have p := stacked ha hp hq
  have eq : (halves M).submatrix finSumFinEquiv.symm id = M := by
    ext i j
    simp only [halves, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq]
  rw [fromRows_toRows, eq] at p
  exact p

end Rank2.UniformElim
