import Rank2.Internal.Jump

/-! Four sites. The two scalar labels on a bicolored induced path
must be the roots of the characteristic polynomial of its red block. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {K : Type} [Field K] {M P Q : Mat2 K} {a b c d x : K}

def Root (M : Mat2 K) (c : K) := c^2 - c*M.trace + M.det = 0

theorem roots (hc : Root M c) (hd : Root M d) (hne : c ≠ d) : Spectrum M c d := by
  unfold Root at *
  have ht : M.trace = c+d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hd - hc
  exact ⟨ht,by rw [ht] at hc; linear_combination hc⟩

theorem Root.adj (hc : Root M c) : Root M.adjugate c := by
  simpa [Root,Matrix.adjugate_fin_two,Matrix.det_fin_two,Matrix.trace_fin_two,
    add_comm,mul_comm] using hc

theorem det_tilt (M : Mat2 K) (x : K) :
    (tilt x M).det = 1+x*M.trace+x^2*M.det := by
  simp [Matrix.det_fin_two,Matrix.trace_fin_two,tilt]; ring

theorem root_formula (hx : x ≠ 0) (hc : (1+x*c)*a = c)
    (hd : (1+x*M.trace+x^2*M.det)*a = c+x*M.det) : Root M c := by
  unfold Root
  apply mul_left_cancel₀ hx
  linear_combination (1+x*M.trace+x^2*M.det)*hc - (1+x*c)*hd

theorem near (hu : IsUnit (tilt x M))
    (he : tilt x (c • (1 : Mat2 K)) * P * tilt x M =
      c • 1 + x • ((c • 1) * M)) :
    (1+x*c) * diag P = c := by
  have hh : tilt x (c • (1 : Mat2 K)) * P = c • 1 := by
    apply hu.mul_right_cancel
    rw [he]
    conv_rhs => rw [tilt,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
  rw [tilt_scalar,Matrix.smul_mul,Matrix.one_mul] at hh
  simpa [diag] using congrArg diag hh

theorem near_rev (hu : IsUnit (tilt x M))
    (he : tilt x M * P * tilt x (c • (1 : Mat2 K)) =
      c • 1 + x • (M * (c • 1))) :
    (1+x*c) * diag P = c := by
  have hh : P * tilt x (c • (1 : Mat2 K)) = c • 1 := by
    apply hu.mul_left_cancel
    rw [← Matrix.mul_assoc,he]
    conv_rhs => rw [tilt,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
  rw [tilt_scalar,Matrix.mul_smul,Matrix.mul_one] at hh
  simpa [diag] using congrArg diag hh

theorem across (hp : Pure P)
    (he : tilt x M.adjugate * P * tilt x M = c • 1 + x • (M.adjugate * M)) :
    (1+x*M.trace+x^2*M.det) * diag P = c+x*M.det := by
  rw [hp.eq,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← adj_tilt,Matrix.adjugate_mul,
    Matrix.adjugate_mul,det_tilt,smul_smul,smul_smul,← add_smul] at he
  simpa [diag,mul_comm] using congrArg diag he

theorem linked_root (hp : Pure P) (hx : x ≠ 0) (hu : IsUnit (tilt x M))
    (he : tilt x (c • (1 : Mat2 K)) * P * tilt x M =
      c • 1 + x • ((c • 1) * M))
    (hf : tilt x M.adjugate * P * tilt x M = c • 1 + x • (M.adjugate * M)) :
    Root M c :=
  root_formula hx (near hu he) (across hp hf)

theorem linked_root_rev (hp : Pure P) (hx : x ≠ 0) (hu : IsUnit (tilt x M.adjugate))
    (he : tilt x M.adjugate * P * tilt x (c • (1 : Mat2 K)) =
      c • 1 + x • (M.adjugate * (c • 1)))
    (hf : tilt x M.adjugate * P * tilt x M = c • 1 + x • (M.adjugate * M)) :
    Root M c :=
  root_formula hx (near_rev hu he) (across hp hf)

end Rank2.Internal.Star
