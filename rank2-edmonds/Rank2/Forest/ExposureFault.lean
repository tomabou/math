import Rank2.Forest.ExposureBoard

/-! The two directions of a cut separate under the same change of
coordinates. Store each remainder as a two-by-two matrix in the
original frame. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


variable {E E' : Mat2 K}

def Fault (a : Left m K) (C : Mid m K) (b : Right m K)
    (x r u t : Fin m) (E : Mat2 K) :=
  raw a C b u t - raw a C b u r*(raw a C b x r)⁻¹*raw a C b x t = pad E

def residual (W : Cells m K) (x r u t : Fin m) :=
  W u t - form (W u r) (W x r) (W x t)

theorem raw_inverse (hf : Framed a b P F G) (hx : P x = true) (hr : P r = true)
    (he : hit a C b x r ≠ 0) :
    raw a C b x r * (addOne (F r) * retract (cells F C G x r) * addOne (G x)) = 1 := by
  rw [hf.hit C hx hr] at he
  rw [unframe hf hx hr]
  have hr' := addOne_inverse (mul_eq_one_comm.mp (hf.inv r hr))
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (addOne (G r)) (addOne (F r)),hr',Matrix.mul_one,
    Matrix.mul_assoc _ (shell _) (retract _),shell_inverse he,Matrix.mul_one]
  exact addOne_inverse (hf.inv x hx)

theorem raw_left (hf : Framed a b P F G) (hx : P x = true) (hr : P r = true)
    (he : hit a C b x r ≠ 0) :
    (raw a C b x r)⁻¹ * raw a C b x r = 1 := by
  have h := raw_inverse hf hx hr he
  rw [Matrix.inv_eq_right_inv h]
  exact mul_eq_one_comm.mp h

theorem unframe_fault (hf : Framed a b P F G) (hx : P x = true) (hr : P r = true)
    (hu : P u = true) (ht : P t = true) (he : hit a C b x r ≠ 0) :
    Fault a C b x r u t (F u * residual (cells F C G) x r u t * G t) := by
  unfold Fault residual
  rw [Matrix.inv_eq_right_inv (raw_inverse hf hx hr he),unframe hf hu ht,
    unframe hf hu hr,unframe hf hx ht,← pad_covariant,← shell_difference,
    ← shell_formula,Matrix.mul_sub,Matrix.sub_mul]
  congr 1
  have hr' := addOne_inverse (mul_eq_one_comm.mp (hf.inv r hr))
  have hx' := addOne_inverse (mul_eq_one_comm.mp (hf.inv x hx))
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (addOne (G r)) (addOne (F r)),hr',Matrix.mul_one,
    Matrix.mul_assoc _ (addOne (G x)) (addOne (F x)),hx',Matrix.mul_one]

theorem Fault.unique (h : Fault a C b x r u t E) (h' : Fault a C b x r u t E') :
    E = E' := pad_injective (h.symm.trans h')

theorem Fault.coordinates (h : Fault a C b x r u t E)
    (hf : Framed a b P F G) (hx : P x = true) (hr : P r = true)
    (hu : P u = true) (ht : P t = true) (he : hit a C b x r ≠ 0) :
    G u*E*F t = residual (cells F C G) x r u t := by
  rw [h.unique (unframe_fault hf hx hr hu ht he)]
  simp only [← Matrix.mul_assoc]
  rw [mul_eq_one_comm.mp (hf.inv u hu),Matrix.one_mul,Matrix.mul_assoc,
    mul_eq_one_comm.mp (hf.inv t ht),Matrix.mul_one]

theorem no_fault_iff (hf : Framed a b P F G) (hx : P x = true) (hr : P r = true)
    (hu : P u = true) (ht : P t = true) (he : hit a C b x r ≠ 0) :
    Fault a C b x r u t 0 ↔ cells F C G u t =
      form (cells F C G u r) (cells F C G x r) (cells F C G x t) := by
  constructor
  · intro h
    have hh := h.coordinates hf hx hr hu ht he
    rw [Matrix.mul_zero,Matrix.zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  · intro h
    have hh := unframe_fault hf hx hr hu ht he
    rwa [residual,h,sub_self,Matrix.mul_zero,Matrix.zero_mul] at hh

theorem both_iff (hf : Framed a b P F G) (hx : P x = true) (hr : P r = true)
    (hu : P u = true) (ht : P t = true) (he : hit a C b x r ≠ 0)
    (he' : hit a C b r x ≠ 0) :
    FitsCells (cells F C G) x r u t ↔ Fault a C b x r u t 0 ∧ Fault a C b r x t u 0 := by
  rw [fits_cells,no_fault_iff hf hx hr hu ht he,no_fault_iff hf hr hx ht hu he']

end Rank2.Expose

