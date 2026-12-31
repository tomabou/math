import Rank2.Extension.Spectrum

/-! A matrix algebra seen in fixed splitting coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Matrix

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  (f : K →+* L) (U : Sq I L) (hU : IsUnit U.det)

def conjugation (hU : IsUnit U.det) : Sq I K →+* Sq I L where
  toFun A := U⁻¹ * (f.mapMatrix A) * U
  map_zero' := by simp
  map_one' := by rw [map_one,Matrix.mul_one,Matrix.nonsing_inv_mul U hU]
  map_add' X Y := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_mul' X Y := by
    have he : U * (U⁻¹ * (f.mapMatrix Y * U)) = f.mapMatrix Y * U := by
      rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv U hU,Matrix.one_mul]
    simp only [map_mul,Matrix.mul_assoc,he]

theorem cancel_conjugation (X : Sq I K) :
    U * conjugation f U hU X * U⁻¹ = f.mapMatrix X := by
  change U * (U⁻¹ * f.mapMatrix X * U) * U⁻¹ = _
  rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, Matrix.mul_nonsing_inv U hU,
    Matrix.one_mul,Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU,Matrix.mul_one]

def splitting (hU : IsUnit U.det) : Spectrum I K L where
  φ := conjugation f U hU
  inj := by
    intro X Y h
    have e : f.mapMatrix X = f.mapMatrix Y := by
      rw [← cancel_conjugation f U hU X,h,cancel_conjugation]
    ext i j
    exact f.injective (congrArg (fun M => M i j) e)

theorem split_see {X : Sq I K} {z : I → L} (h : f.mapMatrix X * U = U * diagonal z)
    (i : I) : (splitting f U hU).See i X (z i) := by
  have he : (splitting f U hU).φ X = diagonal z := by
    change U⁻¹ * f.mapMatrix X * U = _
    rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,Matrix.nonsing_inv_mul U hU,Matrix.one_mul]
  intro j
  rw [he, Matrix.diagonal_apply]
  split <;> simp_all only

theorem split_ground (x : K) (i : I) :
    (splitting f U hU).See i (Matrix.scalar I x) (f x) := by
  apply split_see (z := fun _ => f x)
  have he : f.mapMatrix (Matrix.scalar I x) = Matrix.scalar I (f x) := by
    ext i j
    by_cases hij : i = j <;>
      simp [RingHom.mapMatrix_apply,scalar_apply,hij]
  rw [he,Matrix.scalar_apply]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]

end Rank2.Extension
