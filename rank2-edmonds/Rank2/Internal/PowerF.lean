import Rank2.Internal.Val
import Rank2.Fast.Contract
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Compiling constant-size arithmetic expressions in one indeterminate
into their coefficient vectors. Neither a derivative nor division by
a positive integer is used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Polynomial

inductive PowerF (A : Wire) where
  | fixed (p : Code A Scalar)
  | variableX
  | add (p q : PowerF A)
  | sub (p q : PowerF A)
  | mul (p q : PowerF A)

namespace PowerF
variable {A : Wire} {K : Type} [Field K] [DecidableEq K] {n : ℕ}

def interpreted (x : A K) : PowerF A → K[X]
  | .fixed p => C (val p x)
  | .variableX => X
  | .add p q => interpreted x p + interpreted x q
  | .sub p q => interpreted x p - interpreted x q
  | .mul p q => interpreted x p * interpreted x q

def bound : PowerF A → ℕ
  | .fixed _ => 0
  | .variableX => 1
  | .add p q | .sub p q => max (bound p) (bound q)
  | .mul p q => bound p + bound q

def coefficient : PowerF A → ℕ → Code A Scalar
  | .fixed p,n => if n = 0 then p else .lit false
  | .variableX,n => .lit (decide (n = 1))
  | .add p q,n => .add (coefficient p n) (coefficient q n)
  | .sub p q,n => .sub (coefficient p n) (coefficient q n)
  | .mul p q,n => .sumList (fun i : Fin (n+1) =>
      .mul (coefficient p i.val) (coefficient q (n-i.val))) (List.finRange (n+1))

def vector (p : PowerF A) (n : ℕ) : Code A (Point n) :=
  .tab fun i => coefficient p i.val

theorem degree_le (p : PowerF A) (x : A K) :
    (interpreted x p).natDegree ≤ bound p := by
  induction p with
  | fixed c | variableX => simp [interpreted,bound]
  | add p q hp hq => exact (natDegree_add_le _ _).trans (max_le_max hp hq)
  | sub p q hp hq => exact (natDegree_sub_le _ _).trans (max_le_max hp hq)
  | mul p q hp hq => exact natDegree_mul_le.trans (Nat.add_le_add hp hq)

theorem coefficient_ok (p : PowerF A) (x : A K) (i : ℕ) :
    val (coefficient p i) x = (interpreted x p).coeff i := by
  induction p generalizing i with
  | fixed c =>
    by_cases hi : i = 0 <;> simp [interpreted,coefficient,hi,coeff_C,Ne.symm]
  | variableX => simp [interpreted,coefficient,coeff_X,eq_comm]
  | add p q hp hq => rw [coefficient,val_add,hp,hq,interpreted,coeff_add]
  | sub p q hp hq => rw [coefficient,val_sub,hp,hq,interpreted,coeff_sub]
  | mul p q hp hq =>
    rw [coefficient,val_sumList,interpreted,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (interpreted x p).coeff a * (interpreted x q).coeff b) i,
      ← Fin.sum_univ_eq_sum_range]
    rw [List.finRange,List.map_ofFn,List.sum_ofFn]
    simp [hp,hq]

theorem vector_ok (p : PowerF A) (hb : bound p < n) (x : A K) (t : K) :
    Fast.value (val (vector p n) x) t = eval t (interpreted x p) := by
  rw [Fast.value,eval_eq_sum_range' ((p.degree_le x).trans_lt hb),← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun z => z * t^i.val) (coefficient_ok p x _))

def atValue (p : PowerF A) (x : A K) (t : K) : K := eval t (interpreted x p)

@[simp] theorem at_fixed (p : Code A Scalar) (x : A K) (t : K) :
    atValue (.fixed p) x t = val p x := by simp [atValue,interpreted]
@[simp] theorem at_variable (x : A K) (t : K) :
    atValue .variableX x t = t := by simp [atValue,interpreted]
@[simp] theorem at_add (p q : PowerF A) (x : A K) (t : K) :
    atValue (.add p q) x t = p.atValue x t + q.atValue x t := by simp [atValue,interpreted]
@[simp] theorem at_sub (p q : PowerF A) (x : A K) (t : K) :
    atValue (.sub p q) x t = p.atValue x t - q.atValue x t := by simp [atValue,interpreted]
@[simp] theorem at_mul (p q : PowerF A) (x : A K) (t : K) :
    atValue (.mul p q) x t = p.atValue x t * q.atValue x t := by simp [atValue,interpreted]

end PowerF
end Rank2.Internal
