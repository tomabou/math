import SEDC.Parity
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Two complementary rows and the adjugate

The proof works over any commutative ring of characteristic two, including
at singular matrices. Apply the determinant with row `i` left open to the
identity expressing `det M • eₐ` as a linear combination of rows of `M`.
When row `j` has already been replaced, only the two indices `i,j` survive.
-/

namespace SEDC

set_option autoImplicit false

open Equiv Finset

variable {n : ℕ} {R : Type*} [CommRing R]

private theorem row_expansion (M : Matrix (Fin n) (Fin n) R) (a : Fin n) :
    M.det • (Pi.single a 1 : Fin n → R) = ∑ k, M.adjugate a k • M k := by
  funext l
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem det_row_expansion (M N : Matrix (Fin n) (Fin n) R) (i a : Fin n) :
    M.det * (N.updateRow i (Pi.single a 1)).det =
      ∑ k, M.adjugate a k * (N.updateRow i (M k)).det := by
  rw [← Matrix.det_updateRow_smul, row_expansion, ← Matrix.cramer_transpose_apply,
    map_sum, Finset.sum_apply]
  simp only [Matrix.cramer_transpose_apply, Matrix.det_updateRow_smul]

variable [CharP R 2]

private theorem swapped_row_det (M : Matrix (Fin n) (Fin n) R)
    (i j b : Fin n) (h : i ≠ j) :
    ((M.updateRow j (Pi.single b 1)).updateRow i (M j)).det = M.adjugate b i := by
  have hm : (M.updateRow j (Pi.single b 1)).updateRow i (M j) =
      (M.updateRow i (Pi.single b 1)).submatrix (Equiv.swap i j) id := by
    refine Matrix.ext fun k l => ?_
    by_cases hk : k = i
    · subst k
      simp [h.symm]
    by_cases hk' : k = j
    · subst k
      simp [h.symm]
    simp [Equiv.swap_apply_of_ne_of_ne hk hk', hk, hk']
  rw [hm, Matrix.det_permute, Perm.sign_swap h, Matrix.adjugate_apply]
  simp [CharTwo.neg_eq]

/-- Jacobi's identity, with a two-row minor in finite-difference form.
Neither invertibility nor genericity is needed. -/
theorem det_mul_det₂ (M : Matrix (Fin n) (Fin n) R) (i j a b : Fin n) :
    M.det * det₂ M i j a b =
      M.adjugate a i * M.adjugate b j + M.adjugate a j * M.adjugate b i := by
  by_cases h : i = j
  · subst j
    rw [det₂_same_row, mul_zero, CharTwo.add_self_eq_zero]
  rw [det₂_eq_updateRow M i j a b h, det_row_expansion,
    ← Finset.add_sum_erase _ _ (mem_univ i),
    Finset.sum_eq_single_of_mem j (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)]
  · have hi : (M.updateRow j (Pi.single b 1)).updateRow i (M i) =
        M.updateRow j (Pi.single b 1) := by
      rw [← Matrix.updateRow_ne (M := M) (b := Pi.single b 1) h, Matrix.updateRow_eq_self]
    rw [hi, swapped_row_det M i j b h, Matrix.adjugate_apply M b j]
  · intro k hk hkj
    rw [← Matrix.updateRow_ne (M := M) (b := Pi.single b 1) hkj,
      Matrix.det_updateRow_eq_zero (mem_erase.mp hk).1, mul_zero]

end SEDC
