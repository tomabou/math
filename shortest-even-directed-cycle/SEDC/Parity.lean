import SEDC.ParityDefs

/-!
# Odd permutations from four evaluations of the determinant

In characteristic two a pair of finite differences replaces two rows by
coordinate rows. The other rows are then free to contribute one factor
each. This records the dependence on the rows even when the two matrices
differ. On the diagonal `H X X`, counting how many times a permutation is
marked gives its inversion count modulo two.
-/

namespace SEDC

set_option autoImplicit false

open Equiv Finset

variable {n : ℕ} {R : Type*} [CommRing R] [CharP R 2]

/-- A single increment in row `i` extracts the determinant with that row
replaced by a coordinate vector. -/
theorem det_add_det_single (M : Matrix (Fin n) (Fin n) R) (i a : Fin n) :
    M.det + (M + Matrix.single i a 1).det = (M.updateRow i (Pi.single a 1)).det := by
  have hm : M + Matrix.single i a 1 = M.updateRow i (M i + Pi.single a 1) := by
    rw [Matrix.single_eq_updateRow_zero]
    refine Matrix.ext fun k l => ?_
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  rw [hm, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, CharTwo.add_cancel_left]

private theorem det₂_eq_two_updates (M : Matrix (Fin n) (Fin n) R) (i j a b : Fin n) :
    det₂ M i j a b = (M.updateRow j (Pi.single b 1)).det +
      ((M + Matrix.single i a 1).updateRow j (Pi.single b 1)).det := by
  rw [det₂, add_assoc (_ + _), add_add_add_comm, det_add_det_single, det_add_det_single]

@[simp]
theorem det₂_same_row (M : Matrix (Fin n) (Fin n) R) (i a b : Fin n) :
    det₂ M i i a b = 0 := by
  have hm : (M + Matrix.single i a 1).updateRow i (Pi.single b 1) =
      M.updateRow i (Pi.single b 1) := by
    refine Matrix.ext fun k l => ?_
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk, Matrix.single_apply_of_row_ne (Ne.symm hk)]
  rw [det₂_eq_two_updates, hm, CharTwo.add_self_eq_zero]

/-- Two increments in distinct rows pick out the complementary minor. -/
theorem det₂_eq_updateRow (M : Matrix (Fin n) (Fin n) R) (i j a b : Fin n) (h : i ≠ j) :
    det₂ M i j a b =
      ((M.updateRow j (Pi.single b 1)).updateRow i (Pi.single a 1)).det := by
  have hm : (M + Matrix.single i a 1).updateRow j (Pi.single b 1) =
      M.updateRow j (Pi.single b 1) + Matrix.single i a 1 := by
    refine Matrix.ext fun k l => ?_
    by_cases hk : k = j
    · subst k
      simp [Matrix.single_apply_of_row_ne h]
    · simp [hk]
  rw [det₂_eq_two_updates, hm, det_add_det_single]

/-- In characteristic two there is no sign in the Leibniz expansion. -/
theorem det_eq_sum_perm (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ σ : Perm (Fin n), ∏ k, M k (σ k) := by
  rw [Matrix.det_eq_detp_sub_detp, CharTwo.sub_eq_add, Matrix.detp, Matrix.detp,
    ← Finset.sum_disjUnion Perm.ofSign_disjoint, Perm.ofSign_disjUnion]

omit [CharP R 2] in
private theorem prod_two_rows (f : Fin n → R) (i j : Fin n) (h : i ≠ j) :
    (∏ k, f k) = f i * f j * ∏ k ∈ (univ.erase i).erase j, f k := by
  rw [← Finset.mul_prod_erase univ f (mem_univ i),
    ← Finset.mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨h.symm, mem_univ _⟩), mul_assoc]

/-- Restricted permutation sum, with the two coordinate rows removed. -/
theorem det₂_eq_sum (M : Matrix (Fin n) (Fin n) R) (i j a b : Fin n) (h : i ≠ j) :
    det₂ M i j a b = ∑ σ : Perm (Fin n), if σ i = a ∧ σ j = b then
      ∏ k ∈ (univ.erase i).erase j, M k (σ k) else 0 := by
  rw [det₂_eq_updateRow M i j a b h, det_eq_sum_perm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_two_rows _ i j h, Matrix.updateRow_self, Matrix.updateRow_ne h.symm,
    Matrix.updateRow_self]
  have hr : (∏ k ∈ (univ.erase i).erase j,
      ((M.updateRow j (Pi.single b 1)).updateRow i (Pi.single a 1)) k (σ k)) =
      ∏ k ∈ (univ.erase i).erase j, M k (σ k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨hkj, hk'⟩ := mem_erase.mp hk
    rw [Matrix.updateRow_ne (mem_erase.mp hk').1, Matrix.updateRow_ne hkj]
  rw [hr]
  by_cases ha : σ i = a <;> by_cases hb : σ j = b <;> simp [ha, hb, Pi.single_apply]

omit [CharP R 2] in
private theorem marked_prod (X M : Matrix (Fin n) (Fin n) R)
    (σ : Perm (Fin n)) (i j : Fin n) (h : i ≠ j) :
    (∏ k, if k = i ∨ k = j then X k (σ k) else M k (σ k)) =
      X i (σ i) * X j (σ j) * ∏ k ∈ (univ.erase i).erase j, M k (σ k) := by
  rw [prod_two_rows _ i j h, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨hkj, hk'⟩ := mem_erase.mp hk
  simp [hkj, (mem_erase.mp hk').1]

omit [CharP R 2] in
private theorem sum_marked_images (i j : Fin n) (w : Perm (Fin n) → R) :
    (∑ a, ∑ b, ∑ σ : Perm (Fin n), if σ i = a ∧ σ j = b then w σ else 0) = ∑ σ, w σ := by
  calc
    _ = ∑ a, ∑ σ : Perm (Fin n), if σ i = a then w σ else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases ha : σ i = a <;> simp [ha]
    _ = _ := by rw [Finset.sum_comm]; simp

/-- Every summand chooses exactly one entry per row. In the marked rows it
reads the entry of `X`. All other rows are read from `M`. -/
theorem H_eq_sum (X M : Matrix (Fin n) (Fin n) R) :
    H X M = ∑ σ : Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ σ j < σ i then
        (∏ k, if k = i ∨ k = j then X k (σ k) else M k (σ k)) else 0 := by
  unfold H
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_marked_images i j]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : i < j ∧ b < a
  · rw [if_pos hab, det₂_eq_sum M i j a b hab.1.ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hs : σ i = a ∧ σ j = b
    · obtain ⟨rfl, rfl⟩ := hs
      simp [hab.1, hab.2, marked_prod X M σ i j hab.1.ne]
    · simp [hs]
  · rw [if_neg hab]
    symm
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hs : σ i = a ∧ σ j = b
    · obtain ⟨rfl, rfl⟩ := hs
      simp [hab]
    · simp [hs]

private theorem odd_prod {α : Type*} (s : Finset α) (f : α → ℤˣ) (x : R) :
    (if (∏ k ∈ s, f k) = -1 then x else 0) = ∑ k ∈ s, if f k = -1 then x else 0 := by
  classical
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, ← ih]
    rcases Int.units_eq_one_or (f k) with h | h <;>
      rcases Int.units_eq_one_or (∏ k ∈ s, f k) with hs | hs <;>
      simp [h, hs, h1, CharTwo.add_self_eq_zero]

/-- The indicator of the odd permutations is the inversion count modulo two. -/
theorem odd_eq_sum_inversions (σ : Perm (Fin n)) (x : R) :
    (if σ.sign = -1 then x else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ σ j < σ i then x else 0 := by
  rw [σ.sign_eq_prod_prod_Ioi, odd_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Finset.Ioi i = univ.filter (i < ·) := by ext j; simp
  rw [odd_prod, hi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with hσ | hσ
    · simp [h, hσ, hσ.not_gt, show (1 : ℤˣ) ≠ -1 by decide]
    · simp [h, hσ, hσ.not_gt]
  · simp [h]

/-- With both inputs equal, the marked determinant expression is precisely
the odd part of the permanent. -/
theorem H_self (X : Matrix (Fin n) (Fin n) R) : H X X = X.detp (-1) := by
  rw [H_eq_sum, Matrix.detp, Perm.ofSign, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa only [ite_self] using (odd_eq_sum_inversions σ (∏ k, X k (σ k))).symm

end SEDC
