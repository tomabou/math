import NR15.Root.Reduce

/-! Schur contraction preserves alternation in any characteristic,
including at the consumed coordinates of the compressed matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Schur
open NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A : Matrix I I F} {Q : Finset I}

theorem inv_alt (k : Alt A) (h : Regular A) : Alt (A⁻¹) := by
  intro x
  have prod := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp h))
  have u := k (A⁻¹ *ᵥ x)
  rw [mulVec_mulVec,prod,one_mulVec,dotProduct_comm] at u
  exact u

theorem residual_alt (k : Alt A) (h : Nonsingular A Q) : Alt (residual A Q) := by
  have r : Alt (block A Q) := Binary.restricted k _
  have g : (cols A Q)ᵀ = -(rows A Q) := by
    ext i j
    exact k.entry j i.val
  intro x
  rw [residual,sub_mulVec,dotProduct_sub,k x,left,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,← mulVec_transpose,g,neg_mulVec,neg_dotProduct,
    inv_alt r (nonsingular_iff.mp h),neg_zero,sub_zero]

end NR15.Root.Schur
