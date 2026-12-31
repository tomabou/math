import Rank2.Forest.ExposureSlotScale

/-! A common denominator for a bounded chart, without requiring
the point to be regular during polynomial evaluation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {R T : Type} [CommRing R] [CommRing T]
    {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m R} {b : Right m R} {C : Mid m R}


namespace Slot

def divisor (C : Mid m R) (z : Fin m → R) := 1-C*scale z

def motion (C : Mid m R) (z : Fin m → R) :=
  scale z * (divisor C z).adjugate

def test (a : Left m R) (C : Mid m R) (b : Right m R) (z : Fin m → R) (s : Slot m) :=
  let d := (divisor C z).det
  let p := motion C z
  d * read (d • a + a*p*C) (d • C + C*p*C) (d • b + C*p*b) s

theorem divisor_map (f : R →+* T) (z : Fin m → R) :
    (divisor C z).map f = divisor (C.map f) (f ∘ z) := by
  rw [divisor,divisor,Matrix.map_sub f (map_sub f),Matrix.map_mul,
    Matrix.map_one f (map_zero f) (map_one f),scale_map]

theorem motion_map (f : R →+* T) (z : Fin m → R) :
    (motion C z).map f = motion (C.map f) (f ∘ z) := by
  rw [motion,motion,Matrix.map_mul,map_adj,scale_map,divisor_map]

theorem test_map (f : R →+* T) (z : Fin m → R) (s : Slot m) :
    f (test a C b z s) = test (a.map f) (C.map f) (b.map f) (f ∘ z) s := by
  simp only [test,map_mul,map_det,divisor_map,read_map,Matrix.map_add f (map_add f),
    map_smul,Matrix.map_mul,motion_map]

variable {a : Left m K} {b : Right m K} {C S : Mid m K} {z : Fin m → K}

theorem den_ne : (divisor C z).det ≠ 0 ↔ regular C (scales z) := by
  rw [divisor,scale_field,regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

theorem motion_eq (hr : Resolves C (scales z) S) :
    motion C z = (divisor C z).det • S := by
  have hd := den_ne.mpr hr.regular
  have h : (divisor C z).adjugate = (divisor C z).det • (divisor C z)⁻¹ := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ hd,one_smul]
  rw [motion,h,scale_field,Matrix.mul_smul,←hr.res_eq]
  rfl

theorem test_iff (hr : Resolves C (scales z) S) (s : Slot m) :
    test a C b z s ≠ 0 ↔ read (moveL C S a) (advance C S) (moveR C S b) s ≠ 0 := by
  have hd := den_ne.mpr hr.regular
  unfold test
  simp only [motion_eq hr,Matrix.mul_smul,Matrix.smul_mul,←smul_add,read_scale]
  rw [mul_ne_zero_iff,mul_ne_zero_iff,and_iff_right hd,and_iff_right (pow_ne_zero _ hd)]
  rfl

theorem regular_of_test {s : Slot m} (h : test a C b z s ≠ 0) : regular C (scales z) :=
  den_ne.mp (left_ne_zero_of_mul h)

end Slot
end Rank2.Expose

