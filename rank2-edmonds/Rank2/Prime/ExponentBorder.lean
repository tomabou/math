import Rank2.Prime.ExponentCoefficients
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A second pencil only uses the input and three masks. The reciprocal parameter
occurs once on each of the two diagonal positions for its label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}
  {I : Fin r → Fin n} {J : Fin r → Fin p}

abbrev Axis (r m : ℕ) := Line m ⊕ Fin r

def border (a : Data n p m K) (s t : Support m) (I : Fin r → Fin n) (J : Fin r → Fin p) :
    Matrix (Axis r m) (Axis r m) (Pol m K) :=
  Matrix.fromBlocks
    (Matrix.diagonal fun q : Line m => if t q.1 then X q.1 else 0)
    (-Matrix.of fun q j => C (a.2.2 q.1 q.2 (J j)))
    (Matrix.of fun i q => if s q.1 then C (a.2.1 q.1 (I i) q.2) else 0)
    (Matrix.of fun i j => C (a.1 (I i) (J j)))

def head (m : ℕ) (K : Type) [Field K] :=
  Matrix.diagonal fun q : Line m => coord K q.1

def invHead (m : ℕ) (K : Type) [Field K] :=
  Matrix.diagonal fun q : Line m => (coord K q.1)⁻¹

@[instance_reducible] def inverse (m : ℕ) (K : Type) [Field K] : Invertible (head m K) where
  invOf := invHead m K
  invOf_mul_self := by simp [head,invHead,Matrix.diagonal_mul_diagonal,coord_ne]
  mul_invOf_self := by simp [head,invHead,Matrix.diagonal_mul_diagonal,coord_ne]

theorem det_head (m : ℕ) (K : Type) [Field K] :
    (head m K).det = ∏ i : Fin m, coord K i ^ 2 := by
  rw [head,Matrix.det_diagonal,Fintype.prod_prod_type]
  simp [pow_two]

def high (a : Data n p m K) (J : Fin r → Fin p) : Matrix (Line m) (Fin r) (Fld m K) :=
  Matrix.of fun q j => liftHom m K (a.2.2 q.1 q.2 (J j))

def low (a : Data n p m K) (s : Support m) (I : Fin r → Fin n) :
    Matrix (Fin r) (Line m) (Fld m K) :=
  Matrix.of fun i q => if s q.1 then liftHom m K (a.2.1 q.1 (I i) q.2) else 0

def tail (a : Data n p m K) (I : Fin r → Fin n) (J : Fin r → Fin p) :
    Matrix (Fin r) (Fin r) (Fld m K) :=
  Matrix.of fun i j => liftHom m K (a.1 (I i) (J j))

theorem mapped (a : Data n p m K) (s : Support m) (I : Fin r → Fin n)
    (J : Fin r → Fin p) :
    frac.mapMatrix (border a s (Support.all m) I J) =
      Matrix.fromBlocks (head m K) (-high a J) (low a s I) (tail a I J) := by
  ext i j : 1
  change frac (border a s (Support.all m) I J i j) = _
  rcases i with i | i <;> rcases j with j | j <;>
    simp [border,Matrix.diagonal_apply,Matrix.of_apply,head,tail,high,low,Support.all,
      coord] <;> first | rfl | (split_ifs <;> first | rfl | exact map_zero _)

theorem reduced (a : Data n p m K) (s : Support m) (I : Fin r → Fin n)
    (J : Fin r → Fin p) :
    invert.mapMatrix ((symbolic a s).submatrix I J) =
      tail a I J + low a s I * invHead m K * high a J := by
  ext i j : 1
  change invert (symbolic a s (I i) (J j)) = _
  simp only [symbolic,Matrix.of_apply,tail,invert,map_add,map_sum,eval₂Hom_C,
    Matrix.add_apply,Matrix.mul_apply,Matrix.diagonal_apply,invHead,low,high]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hs : s k <;> simp [hs,entry,mul_add]
  ring

theorem reciprocal (a : Data n p m K) (s : Support m) (I : Fin r → Fin n)
    (J : Fin r → Fin p) :
    Reversed (minor a s I J) (border a s (Support.all m) I J).det := by
  let _ := inverse m K
  rw [Reversed,RingHom.map_det,mapped,Matrix.det_fromBlocks₁₁,det_head,
    Matrix.mul_neg,sub_neg_eq_add,minor,RingHom.map_det,reduced]
  rfl

end Rank2.Exponent

