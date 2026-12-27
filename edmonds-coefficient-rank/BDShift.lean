import BDResp
import Mathlib.Tactic.Abel

/-!
# Translation of a regular center

All equalities involve ordinary finite matrices. The determinant factors
even if the translated point is singular.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
open Matrix

variable {d n : ℕ} {F : Type*} [Field F] {D : Data d n F} {z : Point n F}

lemma Reg.changed (ok : Reg D z) :
    square (change D z) = square D * (gate D z)⁻¹ := by
  have H : (gate D z)⁻¹ = 1 + resp D z * square D := by
    have h := Matrix.nonsing_inv_mul _ ok.unit
    conv at h => lhs; rhs; unfold gate
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_iff_eq_add] at h
    exact h
  rw [change, square_flatMat, H, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]

lemma Reg.factor (ok : Reg D z) (x : Point n F) :
    gate D (z+x) = gate (change D z) x * gate D z := by
  have H : gate D (z+x) = gate D z - drive d x * square D := by
    simp only [gate, drive_add, Matrix.add_mul, sub_add_eq_sub_sub]
  rw [H]
  conv => rhs; lhs; unfold gate
  rw [ok.changed, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ok.unit, Matrix.mul_one]

lemma Reg.translate_iff (ok : Reg D z) (x : Point n F) :
    Reg D (z+x) ↔ Reg (change D z) x := by
  unfold Reg
  rw [ok.factor, Matrix.det_mul, mul_ne_zero_iff]
  exact and_iff_left ok

/-- The affine expression giving the response translated from z. -/
def translated (D : Data d n F) (z : Point n F) (M : Block d n F) :=
  resp D z + (gate D z)⁻¹ * M * (1 + square D * resp D z)

theorem Reg.translate (ok : Reg D z) {x : Point n F} (next : Reg (change D z) x) :
    resp D (z+x) = translated D z (resp (change D z) x) := by
  apply ((ok.translate_iff x).mpr next).unique
  have H : gate D (z+x) = gate D z - drive d x * square D := by
    simp only [gate, drive_add, Matrix.add_mul, sub_add_eq_sub_sub]
  have A : gate D (z+x) * resp D z = drive d z - drive d x * (square D * resp D z) := by
    rw [H, Matrix.sub_mul, ok.equation, Matrix.mul_assoc]
  have B : gate D (z+x) * (gate D z)⁻¹ = gate (change D z) x := by
    rw [ok.factor, Matrix.mul_nonsing_inv_cancel_right _ _ ok.unit]
  rw [translated, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    B, next.equation, Matrix.mul_add, Matrix.mul_one, drive_add, A]
  abel

lemma change_add (ok : Reg D z) {x : Point n F} (next : Reg (change D z) x) :
    change D (z+x) = change (change D z) x := by
  have H : (1 + square D * resp D z) * square D = square (change D z) := by
    rw [Matrix.add_mul, Matrix.one_mul, change, square_flatMat]
  have G : square (change D z) = square D + square D * resp D z * square D := rfl
  conv => lhs; unfold change
  rw [ok.translate next, translated, Matrix.mul_add, Matrix.add_mul, ← add_assoc, ← G,
    ← Matrix.mul_assoc (square D), Matrix.mul_assoc _ (1 + _), H,
    ← Matrix.mul_assoc (square D), ← ok.changed]
  rfl

end BoundedRank
