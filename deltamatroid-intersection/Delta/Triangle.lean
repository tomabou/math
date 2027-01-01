module

public import Delta.Fixed

/-!
# A three-element tie from the introduction

The core result is independent of this example. We compute the actual
root polynomial, using a constant 2-by-2 pivot and a 4-by-4 determinant.
-/
@[expose] public section

namespace Delta.Example
open Finset Matrix Polynomial Sum
open scoped symmDiff
noncomputable section

variable {R : Type*} [CommRing R]

private def core (a b c : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,a,-b,c; -a,0,1-a*b,1; b,a*b-1,0,1; -c,-1,-1,0]

private theorem four (a b c : R) :
    (core a b c).det = (a*b*c-a-b-c)^2 := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    det_fin_three,submatrix_apply,Fin.val_zero,Fin.val_succ]
  change (-1 : R)^0 * 0 * _ + ((-1 : R)^1 * a * _ + ((-1 : R)^2 * (-b) * _ +
    ((-1 : R)^3 * c * _ + 0))) = _
  simp only [zero_mul,mul_zero,zero_add,add_zero]
  norm_num [core,Fin.succAbove]
  ring

private def pivot : Matrix (Fin 2) (Fin 2) R := !![0,1;-1,0]

private def border (a b : R) : Matrix (Fin 2) (Fin 4) R := !![1,a,0,0; 1,0,b,0]

private def tailBlock (c : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,c;0,0,1,1;0,-1,0,1;-c,-1,-1,0]

private theorem triangle_det (a b c : R) :
    (fromBlocks pivot (border a b) (-(border a b)ᵀ) (tailBlock c)).det =
    (a*b*c-a-b-c)^2 := by
  let _ : Invertible (pivot (R := R)) :=
    ⟨-pivot,by ext i j; fin_cases i <;> fin_cases j <;>
      simp [pivot],
     by ext i j; fin_cases i <;> fin_cases j <;>
      simp [pivot]⟩
  have hp : (pivot (R := R)).det = 1 := by simp [pivot,det_fin_two]
  have h : tailBlock c - (-(border a b)ᵀ) * (-pivot) * border a b = core a b c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [border,pivot,tailBlock,core,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [det_fromBlocks₁₁,hp,one_mul,← four]
  exact congrArg Matrix.det h

variable (F : Type*) [Field F]

def triangle : Input (Fin 3) F where
  A := !![0,1,1;-1,0,1;-1,-1,0]
  B := !![0,1,1;-1,0,1;-1,-1,0]
  S := ∅
  T := ∅
  w := ![3,2,2]
  skewA := by ext i j; fin_cases i <;> fin_cases j <;> simp
  skewB := by ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem noNeg : (triangle F).negSet = ∅ := by
  ext i
  simp only [Input.negSet,Finset.mem_filter,Finset.mem_univ,true_and,notMem_empty,iff_false]
  fin_cases i <;> norm_num [triangle]

theorem triangle_root (α : Fin 3 → F) :
    let d := (triangle F).mono α
    (triangle F).attachedDet α star = (d 0*d 1*d 2-d 0-d 1-d 2)^2 := by
  intro d
  let e : Fin 2 ⊕ Fin 4 ≃ Pair (Fin 3) :=
    (finSumFinEquiv (m := 2) (n := 4)).trans (finSumFinEquiv (m := 3) (n := 3)).symm
  let A := ((triangle F).A).map (C : F →+* F[X])
  have hm : (triangle F).global α star = fromBlocks A (diagonal d) (-diagonal d) A := by
    rw [Input.global,pick_star]
    apply Matrix.ext
    rintro (i|i) (j|j) <;>
      simp only [Input.high,Input.lowRows,Input.decode,noNeg] <;>
      simp [A,d,triangle,side,mate,cross,diagonal_apply,Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  have e0 : e (inl 0) = inl 0 := rfl
  have e1 : e (inl 1) = inl 1 := rfl
  have e2 : e (inr 0) = inl 2 := rfl
  have e3 : e (inr 1) = inr 0 := rfl
  have e4 : e (inr 2) = inr 1 := rfl
  have e5 : e (inr 3) = inr 2 := rfl
  have he : ((triangle F).global α star).submatrix e e =
      fromBlocks pivot (border (d 0) (d 1)) (-(border (d 0) (d 1))ᵀ) (tailBlock (d 2)) := by
    rw [hm]
    apply Matrix.ext
    rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
      simp [e0,e1,e2,e3,e4,e5,A,border,pivot,tailBlock,triangle]
  rw [Input.attachedDet_eq,Input.D,← det_submatrix_equiv_self e,he,triangle_det]

/-- The lowest coefficient at degree four vanishes iff the two tied
optima cancel. The degree-seven monomial corresponds to the empty set. -/
theorem triangle_formula (α : Fin 3 → F) :
    (triangle F).attachedDet α star =
      (C (α 0 * α 1 * α 2)*X^7 - C (α 0)*X^3 - C (α 1 + α 2)*X^2)^2 := by
  rw [triangle_root]
  simp [Input.mono,Input.rho,triangle]
  ring

end
end Delta.Example
