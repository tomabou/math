import NR15.Root.Epoch
import NR15.Matrix.Multiply
import NR53.Update

/-! Build the WE4 factors from the base array and a list of pivot IDs.
The returned inverse feeds the synthetic columns, while the two other
arrays are the factors read by ordinary queries. -/
set_option autoImplicit false
namespace NR15.Root.FactorCode
open NR53 Finset Matrix NR53.Skew
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {F : Type} [Field F] [DecidableEq F] {n q : ℕ} {A : Grid F}
  {ids : Mem ℕ} {Q : Finset (Fin n)} {e : Fin q ≃ ↥Q}

abbrev Data (F : Type) := (ℕ × ℕ × ℕ) × Grid F × Mem ℕ
abbrev Output (F : Type) := (Bool × Grid F) × Grid F × Grid F

def gather (n q : ℕ) (A : Grid F) (ids : Mem ℕ) : Grid F :=
  rectangle n q fun i j => A i (ids j)

def build (n q : ℕ) (A : Grid F) (ids : Mem ℕ) : Output F :=
  let inv := Elim.invert q (Chart.minor q A ids ids)
  (inv,Rect.multiply (gather n q A ids) inv.2 n q q,Chart.rightSide q n A ids)

def Names (ids : Mem ℕ) (e : Fin q ≃ ↥Q) : Prop :=
  Chart.Points ids (Subtype.val ∘ e)

omit [DecidableEq F] in
theorem gathered (m : Names ids e) :
    NR53.block n q (gather n q A ids) =
      (Schur.cols (NR53.block n n A) Q).submatrix id e := by
  rw [gather,block_rect]
  ext i j
  change A i.val (ids j.val) = A i.val (e j).val.val
  rw [m j]
  rfl

omit [DecidableEq F] in
theorem gathered_back (m : Names ids e) :
    NR53.block q n (Chart.rightSide q n A ids) =
      (Schur.rows (NR53.block n n A) Q).submatrix e id :=
  Chart.right_eq A m

omit [DecidableEq F] in
theorem gathered_square (m : Names ids e) :
    NR53.block q q (Chart.minor q A ids ids) =
      (Schur.block (NR53.block n n A) Q).submatrix e e :=
  Chart.minor_eq A m m

theorem success (m : Names ids e) :
    (build n q A ids).1.1 = true ↔ Schur.Nonsingular (NR53.block n n A) Q := by
  rw [Schur.nonsingular_iff,NR53.Skew.regular_iff]
  exact (Elim.invert_spec q _).1.trans ((congrArg IsUnit (gathered_square (A:=A) m)).to_iff.trans
    (Matrix.isUnit_submatrix_equiv e e))

theorem computed (m : Names ids e) (reg : Schur.Nonsingular (NR53.block n n A) Q) :
    let out := build n q A ids
    out.1.1 = true ∧
    NR53.block q q out.1.2 = (Schur.block (NR53.block n n A) Q)⁻¹.submatrix e e ∧
    NR53.block n q out.2.1 = (Schur.left (NR53.block n n A) Q).submatrix id e ∧
    NR53.block q n out.2.2 = (Schur.rows (NR53.block n n A) Q).submatrix e id := by
  have ok := (success m).mpr reg
  have inv := (Elim.invert_spec q (Chart.minor q A ids ids)).2 ok
  rw [gathered_square m,Matrix.inv_submatrix_equiv] at inv
  refine ⟨ok,inv,?_,gathered_back m⟩
  change NR53.block n q (wide ((n,q),gather n q A ids,
    (Elim.invert q (Chart.minor q A ids ids)).2) q) = _
  rw [block_wide,gathered m,inv,Matrix.submatrix_mul_equiv]
  rfl

theorem read (m : Names ids e) {S : Finset (Fin n)} {B : Matrix (Fin n) (Fin n) F}
    (h : Schur.Eliminated (NR53.block n n A) Q B S) :
    let out := build n q A ids
    ∀ i ∈ S, ∀ j ∈ S, B i j = A i.val j.val - dot out.2.1 out.2.2 q i.val j.val := by
  let out := build n q A ids
  obtain ⟨_,_,a,b⟩ := computed m h.regular
  have mul : NR53.block n q out.2.1 * NR53.block q n out.2.2 =
      Schur.left (NR53.block n n A) Q * Schur.rows (NR53.block n n A) Q := by
    dsimp only [out]
    rw [a,b,Matrix.submatrix_mul_equiv]
    rfl
  intro _ i hi j hj
  rw [h.factor hi hj,← mul]
  rfl

end NR15.Root.FactorCode
