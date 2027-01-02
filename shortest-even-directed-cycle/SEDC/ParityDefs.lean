import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The two marked entries in the odd-permutation polynomial

The four determinants defining `det₂` can be evaluated at singular matrices as
well. In characteristic two they extract the coefficient of the product of
two formal increments. The outer factors in `H` are read from a separate
matrix, so perturbations of `M` need not perturb either of these factors.
-/

namespace SEDC

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Evaluate the determinant at the four Boolean choices of two increments. -/
def det₂ (M : Matrix (Fin n) (Fin n) R) (i j a b : Fin n) : R :=
  M.det + (M + Matrix.single i a 1).det + (M + Matrix.single j b 1).det +
    (M + Matrix.single i a 1 + Matrix.single j b 1).det

/-- Sum over two marked rows and their inverted images. -/
def H (X M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    if i < j ∧ b < a then X i a * X j b * det₂ M i j a b else 0

end

end SEDC
