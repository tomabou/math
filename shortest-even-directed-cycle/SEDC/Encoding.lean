import SEDC.ParityDefs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic

/-!
# Coordinate encoding of the marked determinant

The two blocks of variables are indexed in row-major order.  The projection
to a matrix works over any coefficient type.  Its interaction with a ring
homomorphism gives both scalar evaluation and change of coefficients for
the polynomial used by the weighted search.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC

variable {n : ℕ} {R S : Type*}

/-- The first block contains the entries used outside the complementary minor. -/
def xIdx (i j : Fin n) : Fin (n*n + n*n) :=
  Fin.castAdd (n*n) (finProdFinEquiv (i,j))

/-- The second block gives independent perturbations inside the minor. -/
def yIdx (i j : Fin n) : Fin (n*n + n*n) :=
  Fin.natAdd (n*n) (finProdFinEquiv (i,j))

@[simp] theorem xIdx_inj {i j a b : Fin n} :
    xIdx i j = xIdx a b ↔ i = a ∧ j = b := by
  simp only [xIdx, Fin.castAdd_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

@[simp] theorem yIdx_inj {i j a b : Fin n} :
    yIdx i j = yIdx a b ↔ i = a ∧ j = b := by
  simp only [yIdx, Fin.natAdd_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

@[simp] theorem xIdx_ne_yIdx (i j a b : Fin n) : xIdx i j ≠ yIdx a b := by
  intro h
  exact ((finProdFinEquiv (i,j)).isLt.trans_le
    (Nat.le_add_right _ (finProdFinEquiv (a,b)).val)).ne (congrArg Fin.val h)

@[simp] theorem yIdx_ne_xIdx (i j a b : Fin n) : yIdx i j ≠ xIdx a b :=
  (xIdx_ne_yIdx a b i j).symm

theorem idx_cases (z : Fin (n*n + n*n)) :
    (∃ i j, z = xIdx i j) ∨ (∃ i j, z = yIdx i j) := by
  cases z using Fin.addCases with
  | left u =>
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    exact .inl ⟨i,j,rfl⟩
  | right u =>
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    exact .inr ⟨i,j,rfl⟩

def Xmat (n : ℕ) (v : Fin (n*n + n*n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => v (xIdx i j)

def Ymat (n : ℕ) (v : Fin (n*n + n*n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => v (yIdx i j)

@[simp] theorem Xmat_apply (v : Fin (n*n + n*n) → R) (i j : Fin n) :
    Xmat n v i j = v (xIdx i j) := rfl

@[simp] theorem Ymat_apply (v : Fin (n*n + n*n) → R) (i j : Fin n) :
    Ymat n v i j = v (yIdx i j) := rfl

/-- The determinant factor and the marked sum share the same inner matrix. -/
def F (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin (n*n + n*n)) R :=
  let X := Xmat n (MvPolynomial.X (R := R))
  let Y := Ymat n (MvPolynomial.X (R := R))
  (X + Y).det * H X (X + Y)

variable [CommRing R] [CommRing S]

theorem map_det₂ (φ : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (i j a b : Fin n) :
    φ (det₂ M i j a b) = det₂ (φ.mapMatrix M) i j a b := by
  have hs (u v : Fin n) :
      φ.mapMatrix (Matrix.single u v 1) = Matrix.single u v 1 := by
    rw [RingHom.mapMatrix_apply, Matrix.map_single, map_one]
  simp only [det₂, map_add, RingHom.map_det, hs]

theorem map_H (φ : R →+* S) (X M : Matrix (Fin n) (Fin n) R) :
    φ (H X M) = H (φ.mapMatrix X) (φ.mapMatrix M) := by
  simp only [H, map_sum, apply_ite φ, map_mul, map_det₂, map_zero,
    RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Any specialization of the formal variables can be made before evaluation. -/
theorem hom_F (φ : MvPolynomial (Fin (n*n + n*n)) R →+* S)
    (v : Fin (n*n + n*n) → S) (hv : ∀ i, φ (MvPolynomial.X i) = v i) :
    φ (F n R) =
      (Xmat n v + Ymat n v).det * H (Xmat n v) (Xmat n v + Ymat n v) := by
  have hx : φ.mapMatrix (Xmat n MvPolynomial.X) = Xmat n v :=
    Matrix.ext fun i j => hv (xIdx i j)
  have hy : φ.mapMatrix (Ymat n MvPolynomial.X) = Ymat n v :=
    Matrix.ext fun i j => hv (yIdx i j)
  simp only [F, map_mul, RingHom.map_det, map_H, map_add, hx, hy]

theorem eval_F (v : Fin (n*n + n*n) → R) :
    MvPolynomial.eval v (F n R) =
      (Xmat n v + Ymat n v).det * H (Xmat n v) (Xmat n v + Ymat n v) :=
  hom_F (MvPolynomial.eval v) v (MvPolynomial.eval_X (f := v))

theorem map_F (n : ℕ) (φ : R →+* S) :
    MvPolynomial.map φ (F n R) = F n S :=
  hom_F _ _ (MvPolynomial.map_X φ)

end SEDC

end
