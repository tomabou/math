import Rank2.Internal.Shift
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Restricting a regular move to the coordinates through which it acts.
Repeated columns in the selector are allowed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer
open scoped Matrix

variable {U V I J K : Type} [Field K] [Fintype U] [Fintype V]
    {B : Matrix U U K} {E : Matrix U V K} {X S : Matrix V V K}

theorem restrict_res (E : Matrix U V K) (h : Resolves (Eᵀ*B*E) X S) :
    Resolves B (E*X*Eᵀ) (E*S*Eᵀ) := by
  constructor
  · simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] using
      congrArg (fun D => E*D*Eᵀ) h.left
  · simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] using
      congrArg (fun D => E*D*Eᵀ) h.right

variable [DecidableEq U] [DecidableEq V]

omit [DecidableEq V] in
theorem restrict_transfer (E : Matrix U V K) (h : Resolves (Eᵀ*B*E) X S)
    (a : Matrix I U K) (b : Matrix U J K) :
    a * res B (E*X*Eᵀ) * b = (a*E) * S * (Eᵀ*b) := by
  rw [(restrict_res E h).res_eq]; simp only [Matrix.mul_assoc]

theorem restrict_det (B : Matrix U U K) (E : Matrix U V K) (X : Matrix V V K) :
    (1 - B*(E*X*Eᵀ)).det = (1 - Eᵀ*B*E*X).det := by
  have he := Matrix.det_one_sub_mul_comm (B*E*X) Eᵀ
  simpa only [Matrix.mul_assoc] using he

theorem restrict_regular (B : Matrix U U K) (E : Matrix U V K) (X : Matrix V V K) :
    regular B (E*X*Eᵀ) ↔ regular (Eᵀ*B*E) X := by
  simp only [regular,Matrix.isUnit_iff_isUnit_det,restrict_det]

end Rank2.Internal
