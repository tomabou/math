import GMP.Panels.Program
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# From the numerical elimination trace to cumulative nonsingularity

The accumulated matrix uses two rows and two columns per success in
chronological order. A determinant identity strips any first pivot.
It applies also to a singular continuation and to repeated row or column
indices. Thus it will prove both directions of the extension criterion.
-/

namespace GMP.Panels.Minor

open Matrix UMP.Root UMP.Root.UnitStep

variable {R J : Type}

abbrev Block (R J : Type) := (R × R) × (J × J)

def atPair {S : Type} (q : S × S) (i : Fin 2) : S := if i = 0 then q.1 else q.2

abbrev Sites (xs : List (Block R J)) := Fin xs.length × Fin 2

def row (xs : List (Block R J)) (i : Sites xs) := atPair (xs.get i.1).1 i.2
def col (xs : List (Block R J)) (j : Sites xs) := atPair (xs.get j.1).2 j.2

/-- The actual cumulative matrix at one depth. -/
def full (A : Table R J) (xs : List (Block R J)) : Matrix (Sites xs) (Sites xs) Bit :=
  Matrix.of fun i j => A (col xs j) (row xs i)

def corner (A : Table R J) (q : Block R J) : Matrix (Fin 2) (Fin 2) Bit :=
  Matrix.of fun i j => A (atPair q.2 j) (atPair q.1 i)

def right (A : Table R J) (q : Block R J) (xs : List (Block R J)) :
    Matrix (Fin 2) (Sites xs) Bit :=
  Matrix.of fun i j => A (col xs j) (atPair q.1 i)

def below (A : Table R J) (q : Block R J) (xs : List (Block R J)) :
    Matrix (Sites xs) (Fin 2) Bit :=
  Matrix.of fun i j => A (atPair q.2 j) (row xs i)

def split (n : ℕ) : Fin 2 ⊕ (Fin n × Fin 2) ≃ Fin (n+1) × Fin 2 where
  toFun := Sum.elim (fun i => (0,i)) (fun x => (x.1.succ,x.2))
  invFun x := Fin.cases (Sum.inl x.2) (fun i => Sum.inr (i,x.2)) x.1
  left_inv := by
    rintro (i|⟨i,j⟩) <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    cases i using Fin.cases <;> simp

theorem grow (A : Table R J) (q : Block R J) (xs : List (Block R J)) :
    (full A (q::xs)).submatrix (split xs.length) (split xs.length) =
      fromBlocks (corner A q) (right A q xs) (below A q xs) (full A xs) := by
  ext i j
  cases i <;> cases j <;>
    simp [full,corner,right,below,row,col,split]

def Legal (A : Table R J) (q : Block R J) : Prop :=
  Cross (A q.2.1) (A q.2.2) q.1.1 q.1.2

variable {A : Table R J} {q : Block R J}

def toPivot (h : Legal A q) : Pivot R Bit :=
  ⟨q.1.1,q.1.2,A q.2.1,A q.2.2,h⟩

theorem legal_iff (A : Table R J) (q : Block R J) :
    Legal A q ↔ (corner A q).det ≠ 0 := by
  rw [det_fin_two]
  simp only [corner,of_apply,atPair,ite_true,one_ne_zero,ite_false]
  rw [mul_comm (A q.2.2 q.1.1),sub_ne_zero]
  rfl

def coefficients (h : Legal A q) (xs : List (Block R J)) : Matrix (Sites xs) (Fin 2) Bit :=
  Matrix.of fun i j => if j = 0 then (toPivot h).left (row xs i)
    else (toPivot h).right (row xs i)

theorem solve (h : Legal A q) (xs : List (Block R J)) :
    coefficients h xs * corner A q = below A q xs := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  have hz (c : R → Bit) (killed : (toPivot h).update c (row xs i) = 0) :
      (toPivot h).left (row xs i) * c q.1.1 +
        (toPivot h).right (row xs i) * c q.1.2 = c (row xs i) := by
    rw [Pivot.update,sub_sub,sub_eq_zero] at killed
    exact killed.symm
  fin_cases j
  · exact hz (A q.2.1) ((toPivot h).killV _)
  · exact hz (A q.2.2) ((toPivot h).killW _)

theorem schur (h : Legal A q) (xs : List (Block R J)) [Invertible (corner A q)] :
    full A xs - below A q xs * ⅟(corner A q) * right A q xs =
      full (update (toPivot h) A) xs := by
  rw [← solve h xs,Matrix.mul_assoc (coefficients h xs),mul_invOf_self,Matrix.mul_one]
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,← sub_sub]
  rfl

theorem det_step (h : Legal A q) (xs : List (Block R J)) :
    (full A (q::xs)).det = (corner A q).det * (full (update (toPivot h) A) xs).det := by
  let _ := invertibleOfIsUnitDet (corner A q)
    (isUnit_iff_ne_zero.mpr ((legal_iff A q).mp h))
  rw [← det_submatrix_equiv_self (split xs.length),grow,det_fromBlocks₁₁,schur h]

theorem regular_step (h : Legal A q) (xs : List (Block R J)) :
    (full A (q::xs)).det ≠ 0 ↔ (full (update (toPivot h) A) xs).det ≠ 0 := by
  rw [det_step h]
  exact ⟨fun nz y => nz (by rw [y,mul_zero]),mul_ne_zero ((legal_iff _ _).mp h)⟩

theorem regular_empty (A : Table R J) : (full A []).det ≠ 0 := by
  let _ : IsEmpty (Sites ([] : List (Block R J))) := ⟨fun i => Fin.elim0 i.1⟩
  rw [det_isEmpty]
  exact one_ne_zero

theorem regular_one (A : Table R J) (q : Block R J) :
    (full A [q]).det ≠ 0 ↔ Legal A q := by
  let e : Fin 2 ≃ Sites [q] :=
    ⟨fun i => (0,i),Prod.snd,fun _ => rfl,fun i => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl⟩
  have he : (full A [q]).submatrix e e = corner A q := by
    ext i j
    rfl
  rw [legal_iff,← he,det_submatrix_equiv_self]

end GMP.Panels.Minor
