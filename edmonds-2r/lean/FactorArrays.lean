import FactorBase
import NetOps

/-! # Array formulas for a Schur complement entry

The output and input vectors are one row and one column, respectively.
Thus the whole transfer network is obtained from five rectangular products,
negations and subtractions.
-/

set_option autoImplicit false
noncomputable section
open Matrix
namespace SymbolicRank

variable {I J K F : Type} [Field F]

namespace Factor

def flatten : Space I F →ₗ[F] (I × Bool → F) :=
  LinearMap.pi fun i => LinearMap.proj i.2 ∘ₗ (pair F).toLinearMap ∘ₗ pr i.1

def upU [DecidableEq I] (s : MatUpdate I J K F) : Matrix J (I × Bool) F :=
  Matrix.of fun i j => s.U (coordV F j) i

def upL [DecidableEq K] (s : MatUpdate I J K F) : Matrix (I × Bool) K F :=
  Matrix.of fun i j => flatten (s.L (Pi.single j 1)) i

variable [Fintype K] [DecidableEq K] (s : MatUpdate I J K F)

/-- Multiplication by the stacked right factor agrees with the linear map. -/
theorem flatten_L (y : K → F) :
    flatten (s.L y) = upL s *ᵥ y := by
  have eq : flatten ∘ₗ s.L = Matrix.toLin' (upL s) := by
    apply (Pi.basisFun F K).ext
    intro j
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  exact LinearMap.congr_fun eq y

section Assemble
variable [Fintype I] (U : I → Matrix J Bool F) (L : I → Matrix Bool K F)

theorem upU_assemble [DecidableEq I] (i : J) (a : I × Bool) :
    upU (assemble U L) i a = U a.1 i a.2 := by
  rw [upU, Matrix.of_apply, coordV, assemble_U, pair_unit,
    Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]

theorem upL_assemble (a : I × Bool) (j : K) :
    upL (assemble U L) a j = L a.1 a.2 j := by
  change pair F ((assemble U L).L (Pi.single j 1) a.1) a.2 = _
  rw [assemble_L, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
end Assemble

variable [Fintype J] [DecidableEq J] [DecidableEq I]
    (A : Matrix J K F) (G : Matrix K J F) (i : J) (j : K) (a b : I × Bool)

theorem entry_coeff :
    netC (matEntry s A G i j) a b = -(upL s * (G * upU s)) a b := by
  change flatten (-s.L (Matrix.toLin' G ((upU s).col b))) a = _
  rw [map_neg, Pi.neg_apply, flatten_L, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  change -((upL s * G) * upU s) a b = _
  rw [Matrix.mul_assoc]

theorem entry_out :
    netA (matEntry s A G i j) a = upU s i a - (A * (G * upU s)) i a := by
  change upU s i a - Matrix.toLin' A (Matrix.toLin' G ((upU s).col a)) i = _
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  change upU s i a - ((A * G) * upU s) i a = _
  rw [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem entry_inp :
    entryV (matEntry s A G i j).b a = upL s a j - (upL s * (G * A)) a j := by
  change flatten (s.L (Pi.single j 1 - Matrix.toLin' G (Matrix.toLin' A (Pi.single j 1)))) a = _
  rw [flatten_L, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    ← Matrix.toLin'_mul_apply, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

end Factor
end SymbolicRank
