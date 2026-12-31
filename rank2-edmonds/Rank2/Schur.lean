import Rank2.Join

/-! Flattening two nested Schur complements is important for the bit bound.
The new pivot is a submatrix of the same original array. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim
open Matrix

variable {T S I J K : Type} [Field K]
  [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]

def schur (X : Matrix T T K) (Y : Matrix T J K) (Z : Matrix I T K) (D : Matrix I J K) :
    Matrix I J K := D - Z * X⁻¹ * Y

theorem schur_transpose (X : Matrix T T K) (Y : Matrix T J K) (Z : Matrix I T K)
    (D : Matrix I J K) :
    (schur X Y Z D)ᵀ = schur Xᵀ Zᵀ Yᵀ Dᵀ := by
  simp [schur,transpose_nonsing_inv,Matrix.mul_assoc]

theorem schur_sub {U V : Type} (X : Matrix T T K) (Y : Matrix T J K)
    (Z : Matrix I T K) (D : Matrix I J K) (f : U → I) (g : V → J) :
    (schur X Y Z D).submatrix f g = schur X (Y.submatrix id g) (Z.submatrix f id)
      (D.submatrix f g) := by
  ext i j
  simp [schur,Matrix.mul_apply]

variable {X : Matrix T T K} {F : Matrix T S K} {G : Matrix S T K} {H : Matrix S S K}

theorem block_solve (hx : X.det ≠ 0) (hh : (schur X F G H).det ≠ 0)
    (Y : Matrix T J K) (B : Matrix S J K) :
    let R := (schur X F G H)⁻¹ * (B - G * X⁻¹ * Y)
    fromBlocks X F G H * fromRows (X⁻¹ * (Y - F * R)) R = fromRows Y B := by
  let R := (schur X F G H)⁻¹ * (B - G * X⁻¹ * Y)
  have hr : (H-G*X⁻¹*F)*R = B - G * X⁻¹ * Y := by
    change schur X F G H * ((schur X F G H)⁻¹ * (B - G * X⁻¹ * Y)) = B - G * X⁻¹ * Y
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh),Matrix.one_mul]
  change fromBlocks X F G H * fromRows (X⁻¹ * (Y - F * R)) R = _
  rw [fromBlocks_mul_fromRows, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hx), Matrix.one_mul, sub_add_cancel, ← Matrix.mul_assoc,
    Matrix.mul_sub, ← Matrix.mul_assoc, sub_add_eq_add_sub, add_sub_assoc, ← Matrix.sub_mul,
    hr, add_sub_cancel]

theorem block_det (hx : X.det ≠ 0) (hh : (schur X F G H).det ≠ 0) :
    (fromBlocks X F G H).det ≠ 0 := by
  let D : Matrix (T ⊕ S) (T ⊕ S) K := 1
  have h := block_solve hx hh D.toRows₁ D.toRows₂
  rw [fromRows_toRows] at h
  exact Matrix.det_ne_zero_of_right_inverse h

theorem block_inverse_mul (hx : X.det ≠ 0) (hh : (schur X F G H).det ≠ 0)
    (Y : Matrix T J K) (B : Matrix S J K) :
    let R := (schur X F G H)⁻¹ * (B - G * X⁻¹ * Y)
    (fromBlocks X F G H)⁻¹ * fromRows Y B = fromRows (X⁻¹ * (Y - F * R)) R := by
  have h := congrArg (fun M => (fromBlocks X F G H)⁻¹ * M) (block_solve hx hh Y B)
  dsimp only at h ⊢
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (block_det hx hh)), Matrix.one_mul] at h
  exact h.symm

theorem nested (hx : X.det ≠ 0) (hh : (schur X F G H).det ≠ 0)
    (Y : Matrix T J K) (B : Matrix S J K)
    (Z : Matrix I T K) (C : Matrix I S K) (D : Matrix I J K) :
    schur (fromBlocks X F G H) (fromRows Y B) (fromCols Z C) D =
      schur (schur X F G H) (schur X Y G B) (schur X F Z C) (schur X Y Z D) := by
  rw [schur, Matrix.mul_assoc, block_inverse_mul hx hh, fromCols_mul_fromRows]
  simp only [schur,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

end Rank2.Elim
