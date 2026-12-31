import Rank2.Pivot

/-!
# Row split in elimination

First eliminate A, then its row complement S = B - (BP)A.
The formulas below never form the wide square matrix PA.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim
open Matrix

variable {I J U K : Type} [Field K] [Fintype I] [Fintype J] [Fintype U]
    {A : Matrix I J K} {P : Matrix J I K} {B : Matrix U J K} {Q : Matrix J U K}
    {r s : ℕ} {f : Fin r ↪ I} {g : Fin r ↪ J} {u : Fin s ↪ U} {v : Fin s ↪ J}

def residual (A : Matrix I J K) (P : Matrix J I K) (B : Matrix U J K) : Matrix U J K :=
  B - B*P*A

def liftRight (A : Matrix I J K) (P : Matrix J I K) (Q : Matrix J U K) : Matrix J U K :=
  Q - P*(A*Q)

def merge (A : Matrix I J K) (P : Matrix J I K) (B : Matrix U J K) (Q : Matrix J U K) :
    Matrix J (I ⊕ U) K :=
  fromCols (P - liftRight A P Q * (B*P)) (liftRight A P Q)

omit [Fintype U] in
theorem lift_zero (h : A*P*A = A) (Q : Matrix J U K) : A * liftRight A P Q = 0 := by
  unfold liftRight
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, sub_self]

omit [Fintype U] in
theorem lift_residual (A : Matrix I J K) (P : Matrix J I K) (B : Matrix U J K)
    (Q : Matrix J U K) : B * liftRight A P Q = residual A P B * Q := by
  simp only [liftRight,residual,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]

theorem merge_mul (h : A*P*A = A) (B : Matrix U J K) (Q : Matrix J U K) :
    fromRows A B * merge A P B Q = fromBlocks (A*P) 0
      (B*P - residual A P B * Q * (B*P)) (residual A P B * Q) := by
  rw [merge, fromRows_mul_fromCols, Matrix.mul_sub, ← Matrix.mul_assoc, lift_zero h,
    Matrix.zero_mul, sub_zero, Matrix.mul_sub, ← Matrix.mul_assoc, lift_residual]

theorem merge_exact (ha : A*P*A = A)
    (hb : residual A P B * Q * residual A P B = residual A P B) :
    fromRows A B * merge A P B Q * fromRows A B = fromRows A B := by
  rw [merge_mul ha, fromBlocks_mul_fromRows, ha, Matrix.zero_mul, add_zero]
  congr 1
  rw [Matrix.sub_mul, Matrix.mul_assoc (residual _ _ _ * Q), sub_add_eq_add_sub,
    add_sub_assoc, ← Matrix.mul_sub, show B-B*P*A = residual A P B from rfl,
    hb, residual, add_sub_cancel]

omit [Fintype U] in
theorem Pinned.residual_col (h : Pinned A P f g) (B : Matrix U J K) (b : Fin r) (i : U) :
    residual A P B i (g b) = 0 := by
  rw [residual, Matrix.sub_apply, Matrix.mul_assoc, h.col_mul, sub_self]

theorem separate (ha : Pinned A P f g) (hb : Pinned (residual A P B) Q u v)
    (a : Fin r) (b : Fin s) : g a ≠ v b := by
  intro he
  have hz : (Q * residual A P B) (v b) (v b) = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [← he, ha.residual_col, mul_zero]
  have hone : (Q * residual A P B) (v b) (v b) = 1 :=
    (congrArg (fun M => M b b) hb.onCols).trans (one_apply_eq b)
  exact one_ne_zero (hone.symm.trans hz)

def rowMap (f : Fin r ↪ I) (u : Fin s ↪ U) : Fin (r+s) ↪ I ⊕ U :=
  finSumFinEquiv.symm.toEmbedding.trans (f.sumMap u)

def colMap (g : Fin r ↪ J) (v : Fin s ↪ J) (h : ∀ a b, g a ≠ v b) : Fin (r+s) ↪ J :=
  finSumFinEquiv.symm.toEmbedding.trans
    ⟨Sum.elim g v, by
      rintro (a|a) (b|b) he
      · exact congrArg Sum.inl (g.injective he)
      · exact (h a b he).elim
      · exact (h b a he.symm).elim
      · exact congrArg Sum.inr (v.injective he)⟩

omit [Fintype I] [Fintype U] in
@[simp] theorem rowMap_inl (f : Fin r ↪ I) (u : Fin s ↪ U) (a : Fin r) :
    rowMap f u (finSumFinEquiv (.inl a)) = .inl (f a) := by
  simp [rowMap]
omit [Fintype I] [Fintype U] in
@[simp] theorem rowMap_inr (f : Fin r ↪ I) (u : Fin s ↪ U) (b : Fin s) :
    rowMap f u (finSumFinEquiv (.inr b)) = .inr (u b) := by
  simp [rowMap]
omit [Fintype J] in
@[simp] theorem colMap_inl (g : Fin r ↪ J) (v : Fin s ↪ J) (h : ∀ a b, g a ≠ v b) (a : Fin r) :
    colMap g v h (finSumFinEquiv (.inl a)) = g a := by
  simp [colMap]
  rfl
omit [Fintype J] in
@[simp] theorem colMap_inr (g : Fin r ↪ J) (v : Fin s ↪ J) (h : ∀ a b, g a ≠ v b) (b : Fin s) :
    colMap g v h (finSumFinEquiv (.inr b)) = v b := by
  simp [colMap]
  rfl


theorem Pinned.merge (ha : Pinned A P f g) (hb : Pinned (residual A P B) Q u v) :
    Pinned (fromRows A B) (merge A P B Q) (rowMap f u) (colMap g v (separate ha hb)) := by
  classical
  refine ⟨?_,?_,?_,merge_exact ha.exact hb.exact⟩
  · intro j hj i
    have hjg : j ∉ Set.range g := by
      rintro ⟨a,rfl⟩
      exact hj ⟨_,colMap_inl _ _ _ a⟩
    have hjv : j ∉ Set.range v := by
      rintro ⟨b,rfl⟩
      exact hj ⟨_,colMap_inr _ _ _ b⟩
    have ht (l : U) : liftRight A P Q j l = 0 := by
      simp [liftRight, Matrix.mul_apply, ha.offRow j hjg, hb.offRow j hjv]
    cases i with
    | inl a =>
      rw [Elim.merge, fromCols_apply_inl, Matrix.sub_apply, ha.offRow j hjg, Matrix.mul_apply]
      simp [ht]
    | inr b => exact ht b
  · rintro (i|i) hi j
    · have hi' : i ∉ Set.range f := by
        rintro ⟨a,rfl⟩
        exact hi ⟨_,rowMap_inl _ _ a⟩
      rw [Elim.merge, fromCols_apply_inl, ← Matrix.mul_assoc]
      simp [Matrix.mul_apply, ha.offCol i hi']
    · have hi' : i ∉ Set.range u := by
        rintro ⟨b,rfl⟩
        exact hi ⟨_,rowMap_inr _ _ b⟩
      rw [Elim.merge, fromCols_apply_inr, liftRight, ← Matrix.mul_assoc]
      simp [Matrix.mul_apply, hb.offCol i hi']
  · rw [merge_mul ha.exact]
    ext i j
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
    obtain ⟨b,rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    cases a <;> cases b <;>
      simp only [rowMap_inl,rowMap_inr] <;>
      simp [ha.onRow, hb.onRow, hb.row_mul, Matrix.one_apply]

theorem Pivot.merge (ha : Pivot A r P) (hb : Pivot (residual A P B) s Q) :
    Pivot (fromRows A B) (r+s) (Elim.merge A P B Q) := by
  obtain ⟨f,g,ha⟩ := ha
  obtain ⟨u,v,hb⟩ := hb
  exact ⟨_,_,ha.merge hb⟩

end Rank2.Elim
