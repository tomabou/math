import GMP.Panels.Pf
import GMP.Panels.Front
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cumulative residuals through bordered determinants

Every statement uses the same inverse, including the formulas for
an individual residual entry and for any future rectangular minor.
-/

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}

noncomputable def left (A : Matrix X X Bit) (u : I → X) :=
  (A.submatrix id u) * (A.submatrix u u)⁻¹

noncomputable def after (A : Matrix X X Bit) (u : I → X) :=
  A - left A u * A.submatrix u id

theorem after_apply (A : Matrix X X Bit) (u : I → X) (x y : X) :
    after A u x y = A x y - ∑ i, left A u x i * A (u i) y := by
  simp [after,mul_apply]

theorem unused {x : X} (off : ∀ i, A x (u i) = 0) (y : X) :
    after A u x y = A x y := by
  have eql (j : I) : left A u x j = 0 := by simp [left,mul_apply,off]
  rw [after_apply]
  simp [eql]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem blocks (A : Matrix X X Bit) (u : I → X) (v w : J → X) :
    A.submatrix (Sum.elim u v) (Sum.elim u w) =
      fromBlocks (A.submatrix u u) (A.submatrix u w)
        (A.submatrix v u) (A.submatrix v w) := by
  ext i j
  cases i <;> cases j <;> rfl

omit [Fintype J] [DecidableEq J] in
theorem corner (A : Matrix X X Bit) (u : I → X) (v w : J → X) :
    A.submatrix v w - A.submatrix v u * (A.submatrix u u)⁻¹ * A.submatrix u w =
      (after A u).submatrix v w := by
  ext i j
  simp [after,left,mul_apply]

theorem border (reg : (A.submatrix u u).det ≠ 0) (v w : J → X) :
    (A.submatrix (Sum.elim u v) (Sum.elim u w)).det = ((after A u).submatrix v w).det := by
  let : Invertible (A.submatrix u u) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr reg)
  rw [blocks,det_fromBlocks₁₁,invOf_eq_nonsing_inv,corner,Pf.nonzero _ reg,one_mul]

theorem single (reg : (A.submatrix u u).det ≠ 0) (x y : X) :
    (A.submatrix (Sum.elim u (fun _ : Unit => x)) (Sum.elim u (fun _ : Unit => y))).det =
      after A u x y := by
  rw [border reg,det_unique]
  rfl

theorem commuting (reg : (A.submatrix u u).det ≠ 0)
    (symm : ∀ x y, A x y = A y x) (x y : X) :
    after A u x y = after A u y x := by
  rw [← single reg,← single reg y,← det_transpose,transpose_submatrix]
  have e : A.transpose = A := Matrix.ext (fun i j => symm _ _)
  rw [e]

theorem stage (reg : (A.submatrix u u).det ≠ 0)
    (next : ((after A u).submatrix v v).det ≠ 0) :
    after A (Sum.elim u v) = after (after A u) v := by
  have complete := (border reg v v).trans_ne next
  ext x y
  rw [← single complete,← single next,← border reg]
  let e := Equiv.sumAssoc I J Unit
  rw [← det_submatrix_equiv_self e,submatrix_submatrix]
  have leg (z : X) : (Sum.elim u (Sum.elim v fun _ : Unit => z)) ∘ e =
      Sum.elim (Sum.elim u v) (fun _ : Unit => z) := by
    funext i
    rcases i with (i|j)|q <;> rfl
  rw [leg,leg]

end GMP.Panels.Residue
