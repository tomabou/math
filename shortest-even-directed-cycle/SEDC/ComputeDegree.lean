import SEDC.Normalized
import SEDC.Parity
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Individual degrees

Each coordinate belongs to one column in either block. Left multiplication
by a constant matrix preserves this property, as does replacing a row by
a constant row. Thus every adjugate entry in the normalized chart is
affine in each coordinate separately.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC

open MvPolynomial

namespace Compute

variable {k : Type} [Field k] {n : ℕ}

/-- The common column index for both blocks of variables. -/
def col (z : Fin (n*n+n*n)) : Fin n :=
  Fin.addCases (motive := fun _ => Fin n) (fun i => (finProdFinEquiv.symm i).2)
    (fun i => (finProdFinEquiv.symm i).2) z

@[simp] theorem col_xIdx (i j : Fin n) : col (xIdx i j) = j := by
  simp only [col, xIdx, Fin.addCases_left, Equiv.symm_apply_apply]

@[simp] theorem col_yIdx (i j : Fin n) : col (yIdx i j) = j := by
  simp only [col, yIdx, Fin.addCases_right, Equiv.symm_apply_apply]

variable (k) in
theorem degX (z : Fin (n*n+n*n)) (i j : Fin n) :
    degreeOf z (Xmat n (X (R := k)) i j) ≤ if j = col z then 1 else 0 := by
  by_cases h : z = xIdx i j
  · subst z
    simp [degreeOf_X]
  · simp [degreeOf_X, h]

variable (k) in
theorem degY (z : Fin (n*n+n*n)) (i j : Fin n) :
    degreeOf z (Ymat n (X (R := k)) i j) ≤ if j = col z then 1 else 0 := by
  by_cases h : z = yIdx i j
  · subst z
    simp [degreeOf_X]
  · simp [degreeOf_X, h]

variable (k) in
theorem degM (z : Fin (n*n+n*n)) (i j : Fin n) :
    degreeOf z ((Xmat n (X (R := k)) + Ymat n (X (R := k))) i j) ≤
      if j = col z then 1 else 0 :=
  (degreeOf_add_le z ..).trans (max_le (degX k z i j) (degY k z i j))

theorem degSum {σ ι : Type} [Fintype ι] {z : σ} {D : ℕ}
    {p : ι → MvPolynomial σ k} (h : ∀ u, degreeOf z (p u) ≤ D) :
    degreeOf z (∑ u, p u) ≤ D :=
  (degreeOf_sum_le z Finset.univ p).trans (Finset.sup_le fun u _ => h u)

theorem degProd {z : Fin (n*n+n*n)} {p : Fin n → MvPolynomial (Fin (n*n+n*n)) k}
    (σ : Equiv.Perm (Fin n))
    (h : ∀ u, degreeOf z (p u) ≤ if σ u = col z then 1 else 0) :
    degreeOf z (∏ u, p u) ≤ 1 := by
  apply (degreeOf_prod_le z Finset.univ p).trans
  refine (Finset.sum_le_sum (fun u _ => h u)).trans ?_
  rw [Equiv.sum_comp σ (fun j => if j = col z then 1 else (0 : ℕ))]
  simp

/-- Affine dependence in one column suffices, including at singular points. -/
theorem degDet {z : Fin (n*n+n*n)}
    {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n*n+n*n)) k)}
    (h : ∀ i j, degreeOf z (A i j) ≤ if j = col z then 1 else 0) :
    degreeOf z A.det ≤ 1 := by
  rw [Matrix.det_apply']
  apply degSum
  intro σ
  have hd : degreeOf z (∏ i, A (σ i) i) ≤ 1 :=
    degProd (Equiv.refl _) (fun i => h (σ i) i)
  simpa only [map_intCast] using (degreeOf_C_mul_le _ z
    ((Equiv.Perm.sign σ : ℤ) : k)).trans hd

theorem degAdj {z : Fin (n*n+n*n)}
    {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n*n+n*n)) k)}
    (h : ∀ i j, degreeOf z (A i j) ≤ if j = col z then 1 else 0)
    (i j : Fin n) :
    degreeOf z (A.adjugate i j) ≤ 1 := by
  rw [Matrix.adjugate_apply]
  apply degDet
  intro u v
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split <;> simp
  · exact h _ _

theorem degNormAdj {z : Fin (n*n+n*n)}
    {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n*n+n*n)) k)}
    (hA : ∀ i j, degreeOf z (A i j) ≤ if j = col z then 1 else 0)
    (R : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    degreeOf z (((1 + R.map (C (σ := Fin (n*n+n*n))) * A).adjugate *
      R.map (C (σ := Fin (n*n+n*n)))) i j) ≤ 1 := by
  have h (u v : Fin n) :
      degreeOf z ((1 + R.map (C (σ := Fin (n*n+n*n))) * A) u v) ≤
        if v = col z then 1 else 0 := by
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    apply (degreeOf_add_le z ..).trans
    apply max_le
    · split <;> simp
    apply degSum
    intro l
    rw [Matrix.map_apply]
    exact (degreeOf_C_mul_le ..).trans (hA l v)
  rw [Matrix.mul_apply]
  apply degSum
  intro l
  rw [Matrix.map_apply]
  exact (degreeOf_mul_C_le ..).trans (degAdj h i l)

theorem degMark {σ : Type} {z : σ}
    {B Q : Matrix (Fin n) (Fin n) (MvPolynomial σ k)}
    (hb : ∀ i j, degreeOf z (B i j) ≤ 1) (hq : ∀ i j, degreeOf z (Q i j) ≤ 1) :
    degreeOf z (mark B Q) ≤ 4 := by
  unfold mark
  apply degSum
  intro i
  apply degSum
  intro j
  apply degSum
  intro a
  apply degSum
  intro b
  split
  · apply (degreeOf_mul_le z ..).trans
    have h₁ : degreeOf z (B i a * B j b) ≤ 2 :=
      (degreeOf_mul_le z ..).trans (Nat.add_le_add (hb i a) (hb j b))
    have h₂ : degreeOf z (Q a i * Q b j + Q a j * Q b i) ≤ 2 :=
      (degreeOf_add_le z ..).trans (max_le
        ((degreeOf_mul_le z ..).trans (Nat.add_le_add (hq a i) (hq b j)))
        ((degreeOf_mul_le z ..).trans (Nat.add_le_add (hq a j) (hq b i))))
    exact Nat.add_le_add h₁ h₂
  · simp

end Compute

open Compute

theorem normF_degree {n : ℕ} {k : Type} [Field k]
    (B R : Matrix (Fin n) (Fin n) k) (z : Fin (n*n+n*n)) :
    degreeOf z (normF B R) ≤ 4 := by
  unfold normF
  apply degMark _ (degNormAdj (degM k z) R)
  intro i j
  rw [Matrix.add_apply, Matrix.map_apply]
  apply (degreeOf_add_le z ..).trans
  refine max_le (by simp) ((degX k z i j).trans ?_)
  split <;> simp

/-- Each determinant term and each marked term uses exactly one entry per row. -/
theorem F_degree (n : ℕ) (k : Type) [Field k] [CharP k 2]
    (z : Fin (n*n+n*n)) :
    degreeOf z (F n k) ≤ 2 := by
  unfold F
  apply (degreeOf_mul_le z ..).trans
  change _ ≤ (1 : ℕ) + 1
  refine Nat.add_le_add (degDet (degM k z)) ?_
  rw [H_eq_sum]
  apply degSum
  intro σ
  apply degSum
  intro i
  apply degSum
  intro j
  split
  · apply degProd σ
    intro u
    split
    · exact degX k z u (σ u)
    · exact degM k z u (σ u)
  · simp

end SEDC

end
