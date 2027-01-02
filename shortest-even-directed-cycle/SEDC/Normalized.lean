import SEDC.Encoding
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The normalized marked polynomial

A frame consists of an arbitrary outer matrix `X` and a second matrix `R`.
When `R` is invertible it describes the point `(X, R⁻¹-X)`. The polynomial
below extends the normalized translation to all frames. In particular, a
singular frame can be probed without ever taking its inverse.
-/

noncomputable section
set_option autoImplicit false
namespace SEDC

open MvPolynomial

variable {n : ℕ} {k : Type*} [CommRing k]

/-- The bilinear expression in the two marked adjugate entries. -/
def mark (X Q : Matrix (Fin n) (Fin n) k) : k :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    if i < j ∧ b < a then
      X i a * X j b * (Q a i * Q b j + Q a j * Q b i)
    else 0

/-- The perturbation has two independent blocks. -/
def normF (B R : Matrix (Fin n) (Fin n) k) : MvPolynomial (Fin (n*n+n*n)) k :=
  let v := X (σ := Fin (n*n+n*n)) (R := k)
  let r := R.map (C (σ := Fin (n*n+n*n)))
  mark (B.map C + Xmat n v) ((1 + r * (Xmat n v + Ymat n v)).adjugate * r)

variable {S : Type*} [CommRing S]

theorem map_mark (φ : k →+* S) (B Q : Matrix (Fin n) (Fin n) k) :
    φ (mark B Q) = mark (φ.mapMatrix B) (φ.mapMatrix Q) := by
  simp only [mark, map_sum, apply_ite φ, map_mul, map_add, map_zero,
    RingHom.mapMatrix_apply, Matrix.map_apply]

theorem hom_normF (φ : MvPolynomial (Fin (n*n + n*n)) k →+* S) (f : k →+* S)
    (v : Fin (n*n + n*n) → S) (hf : ∀ x, φ (C x) = f x) (hv : ∀ i, φ (X i) = v i)
    (B Q : Matrix (Fin n) (Fin n) k) :
    φ (normF B Q) = mark (B.map f + Xmat n v)
      ((1 + Q.map f * (Xmat n v + Ymat n v)).adjugate * Q.map f) := by
  have hc (A : Matrix (Fin n) (Fin n) k) :
      φ.mapMatrix (A.map C) = A.map f :=
    Matrix.ext fun i j => hf (A i j)
  have hx : φ.mapMatrix (Xmat n X) = Xmat n v :=
    Matrix.ext fun i j => hv (xIdx i j)
  have hy : φ.mapMatrix (Ymat n X) = Ymat n v :=
    Matrix.ext fun i j => hv (yIdx i j)
  simp only [normF, map_mark, map_add, map_mul, map_one, RingHom.map_adjugate, hc, hx, hy]

theorem eval_normF (v : Fin (n*n + n*n) → k) (B Q : Matrix (Fin n) (Fin n) k) :
    eval v (normF B Q) = mark (B + Xmat n v)
      ((1 + Q * (Xmat n v + Ymat n v)).adjugate * Q) :=
  hom_normF (eval v) (RingHom.id k) v (eval_C (f := v)) (eval_X (f := v)) B Q

end SEDC

end
