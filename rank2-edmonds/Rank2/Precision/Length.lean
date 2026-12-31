import Rank2.Precision.Raw

/-! Size of the explicit input, with the three dimensions in binary.
This convention covers empty dimensions as well. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Precision
open Polynomial Pencil

variable {n p m : ℕ} {I J : Type} [Fintype I] [Fintype J]

def matrixLength (A : Matrix I J ℚ) : ℕ :=
  ∑ i, ∑ j, length (A i j)

def binaryLength (a : Data n p m ℚ) : ℕ :=
  1+n.size+p.size+m.size+matrixLength (base a)+matrixLength (u a)+matrixLength (v a)

theorem entry_length (A : Matrix I J ℚ) : entries A ≤ matrixLength A :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (lengths (A i j)).1

theorem binary_le (a : Data n p m ℚ) : inputLength a ≤ binaryLength a := by
  have := entry_length (base a)
  have := entry_length (u a)
  have := entry_length (v a)
  unfold inputLength binaryLength
  omega

theorem dimensions (a : Data n p m ℚ) : (2+n+p+m).size ≤ binaryLength a + 3 := by
  let t := binaryLength a
  have hn : n < 2^t := Nat.size_le.mp (by unfold t binaryLength; omega)
  have hp : p < 2^t := Nat.size_le.mp (by unfold t binaryLength; omega)
  have hm : m < 2^t := Nat.size_le.mp (by unfold t binaryLength; omega)
  change (2+n+p+m).size ≤ t+3
  rw [Nat.size_le,pow_add]
  norm_num
  omega

theorem eval_le (P : ℕ[X]) {u v : ℕ} (h : u ≤ v) : P.eval u ≤ P.eval v := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [eval_add,eval_add]; exact Nat.add_le_add hp hq
  | monomial k c =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

def bound (P : ℕ[X]) := P + X + C 3

theorem bound_eval (P : ℕ[X]) (a : Data n p m ℚ) :
    (bound P).eval (binaryLength a) = P.eval (binaryLength a) + binaryLength a + 3 := by
  simp only [bound,eval_add,eval_X,eval_C]

end Rank2.Precision
