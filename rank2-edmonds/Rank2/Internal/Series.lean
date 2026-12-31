import Rank2.Internal.Universal
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Directional transfer moments with arbitrary integral-domain coefficients. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Polynomial
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] {m : ℕ}
    {I J U : Type} [Fintype J] [DecidableEq J]

def kernel (A : Matrix J J R) : Matrix J J R[X] := 1-(X : R[X]) • A.map C

omit [IsDomain R] in
theorem kernel_zero (A : Matrix J J R) :
    (evalRingHom 0).mapMatrix (kernel A) = 1 := by
  rw [kernel, map_sub, map_one, RingHom.mapMatrix_apply]
  have e : ((X : R[X]) • A.map C).map (evalRingHom 0) = 0 := by
    ext i j
    simp
  rw [e, sub_zero]

omit [IsDomain R] in
theorem coeff_zero (A : Matrix J J R) (l : Matrix I J R) (r : Matrix J U R)
    (h : l.map C * (kernel A).adjugate * r.map C = 0) :
    l * r = 0 := by
  have e : (kernel A).adjugate.map (evalRingHom 0) = 1 := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate,kernel_zero,Matrix.adjugate_one]
  have eh := congrArg (fun M => M.map (evalRingHom 0)) h
  have hm {P Q : Type} (a : Matrix P Q R) : (a.map C).map (evalRingHom 0) = a := by
    ext i j
    simp
  simpa only [Matrix.map_mul, e, hm, Matrix.map_zero _ (map_zero _), Matrix.mul_one] using eh

theorem coeff_next (A : Matrix J J R) (l : Matrix I J R) (r : Matrix J U R)
    (h : l.map C * (kernel A).adjugate * r.map C = 0) :
    (l*A).map C * (kernel A).adjugate * r.map C = 0 := by
  have h0 := coeff_zero A l r h
  have he := congrArg (fun M => l.map C * M * r.map C) (Matrix.mul_adjugate (kernel A))
  have e : l.map C * r.map C = 0 := by
    rw [← Matrix.map_mul,h0,Matrix.map_zero _ (map_zero _)]
  have hh : (X : R[X]) • ((l*A).map C * (kernel A).adjugate * r.map C) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,e,smul_zero] at he
    have hd : kernel A * (kernel A).adjugate =
        (kernel A).adjugate - (X : R[X]) • (A.map C * (kernel A).adjugate) := by
      conv_lhs => lhs; unfold kernel
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [hd,Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,h,
      zero_sub,neg_eq_zero, ← Matrix.mul_assoc, ← Matrix.map_mul] at he
    exact he
  apply Matrix.ext
  intro i j
  have hd := congrFun (congrFun hh i) j
  change X * (((l*A).map C * (kernel A).adjugate * r.map C) i j) = 0 at hd
  exact (mul_eq_zero.mp hd).resolve_left X_ne_zero

theorem coeff_all (A : Matrix J J R) (l : Matrix I J R) (r : Matrix J U R)
    (h : l.map C * (kernel A).adjugate * r.map C = 0) (n : ℕ) :
    l*A^n*r = 0 := by
  induction n generalizing l with
  | zero => simpa using coeff_zero A l r h
  | succ n ih =>
    rw [pow_succ',← Matrix.mul_assoc]
    exact ih _ (coeff_next _ _ _ h)

variable {a : Left m K} {B : Mid m K} {b : Right m K} {s : Support m} {t : Fin m → K}

theorem Vanishes.moment (h : Vanishes a B b s t) (f : K →+* R) (y : Fin m → R)
    (hy : ∀ i, s i = false → y i = 0) (n : ℕ) :
    a.map f * scale y * (B.map f * scale y)^n * b.map f = 0 := by
  let Y := scale y
  let g := (C : R →+* R[X]).comp f
  let z := fun i => X * C (y i)
  have hz : ∀ i, s i = false → z i = 0 := by
    intro i hi
    simp [z, hy i hi]
  have eq : scale z = (X : R[X]) • Y.map C := by
    rw [show z = fun i => X * (C ∘ y) i from rfl, scale_smul]
    unfold Y
    rw [scale_map]
  have hp := h.specialize g z hz
  rw [numerator, eq, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul] at hp
  apply coeff_all
  rw [kernel,Matrix.map_mul, Matrix.map_mul]
  apply Matrix.ext
  intro i j
  have hd := congrFun (congrFun hp i) j
  exact (mul_eq_zero.mp (show (X : R[X]) * _ = 0 from hd)).resolve_left X_ne_zero

end Rank2.Internal
