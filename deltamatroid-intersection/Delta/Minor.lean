module

public import Delta.Input
public import Mathlib.Tactic.FinCases

/-! A two-row determinant identity over a domain, with no division. -/
@[expose] public section

namespace Delta
open Matrix Finset
noncomputable section

variable {n : Type*} [DecidableEq n] [Fintype n] {R : Type*} [CommRing R]

/-- Off a principal block, all *rows* agree with a scalar matrix. -/
theorem det_mask (M : Matrix n n R) (S : Finset n) (d : R)
    (h : ∀ i ∉ S, ∀ j, M i j = d * (1 : Matrix n n R) i j) :
    M.det = (M.submatrix (fun i : S => i.val) (fun i : S => i.val)).det *
      d ^ (Fintype.card {i // i ∉ S}) := by
  let e := Equiv.sumCompl fun i => i ∈ S
  let B := M.submatrix (fun i : S => i.val) (fun i : {i // i ∉ S} => i.val)
  have eq : M.submatrix e e = Matrix.fromBlocks
      (M.submatrix (fun i : S => i.val) (fun i : S => i.val)) B 0
      (d • (1 : Matrix {i // i ∉ S} {i // i ∉ S} R)) := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · change M i.val j.val = 0
      rw [h i i.property, one_apply_ne (by
        intro he
        exact i.property (he.symm ▸ j.property)), mul_zero]
    · change M i.val j.val = _
      rw [h i i.property]
      simp only [fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Subtype.ext_iff]
  rw [← det_submatrix_equiv_self e M, eq, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one]

private def two (i j : n) (h : i ≠ j) : Fin 2 ≃ ↥({i,j} : Finset n) where
  toFun k := if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  invFun k := if k.val = i then 0 else 1
  left_inv := by intro k; fin_cases k <;> simp [h.symm]
  right_inv := by
    rintro ⟨k, hk⟩
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [h.symm]

theorem det_mask_pair (M : Matrix n n R) {i j : n} (hne : i ≠ j) (d : R)
    (h : ∀ l, l ≠ i → l ≠ j → ∀ k, M l k = d * (1 : Matrix n n R) l k) :
    M.det = (M i i * M j j - M i j * M j i) *
      d ^ (Fintype.card {l // l ∉ ({i,j} : Finset n)}) := by
  rw [det_mask M {i,j} d (by
    intro l hl
    simp at hl
    exact h l hl.1 hl.2), ← det_submatrix_equiv_self (two i j hne), det_fin_two]
  rfl

/-- Changing just rows i and j. The two relevant columns of the adjugate
serve as coordinates on the kernel of the other rows. -/
theorem det_two_rows [IsDomain R] (P M : Matrix n n R) {i j : n} (hne : i ≠ j)
    (hp : P.det ≠ 0) (h : ∀ l, l ≠ i → l ≠ j → ∀ k, M l k = P l k) :
    M.det * P.det =
      (M * P.adjugate) i i * (M * P.adjugate) j j -
      (M * P.adjugate) i j * (M * P.adjugate) j i := by
  have rel (L : Matrix n n R) (hl : ∀ l, l ≠ i → l ≠ j → ∀ k, L l k = P l k) :=
    det_mask_pair (L * P.adjugate) hne P.det (by
      intro l hi hj k
      rw [show (L * P.adjugate) l k = (P * P.adjugate) l k by
        simp only [Matrix.mul_apply, hl l hi hj], mul_adjugate]
      rfl)
  have r := rel P (by intros; rfl)
  have s := rel M h
  rw [det_mul, mul_adjugate] at r
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne hne, mul_one, mul_zero,
    zero_mul, sub_zero, mul_assoc] at r
  rw [det_mul, mul_left_cancel₀ hp r, ← mul_assoc] at s
  exact mul_right_cancel₀ (pow_ne_zero _ hp) s

end
end Delta
