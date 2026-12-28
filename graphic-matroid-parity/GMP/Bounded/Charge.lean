import GMP.Bounded.Program
import GMP.Solver.Overhead

/-!
# Paying for the checked implementation including routing

The baseline count includes the original sparse instructions. Bounds
on the number of visits use that baseline and the same control flow.
The final statement charges the checked trace, even when a rejected
read has made it shorter than the baseline.
-/

namespace GMP.Execution.Code

open Expansion

variable {F X Y : Type} [Field F] [DecidableEq F]
  (p : Code F X Y) {x : X} {z : Log Y} {C R : ℝ}

/-- Replacing the routines costs at most a factor 3/2. -/
theorem safe_charge (run : p.Safe x z) (unit : 1 ≤ R) (pos : 0 ≤ C)
    (price : ((p.eval x).2.length : ℝ) ≤ C*R) :
    (z.2.length : ℝ) ≤ (3*C/2)*R ∧
    ∀ v e q : ℕ, q ≤ v*visits p.base x + e*z.2.length →
      ((z.2.length+q : ℕ) : ℝ) ≤
        (3*C/2 + ((v*nodes p.base+e : ℕ) : ℝ)*(3*C/2+1))*R := by
  have both := (safe_result run).2.lengths
  have scale : 2*(z.2.length : ℝ) ≤ 3*((p.eval x).2.length : ℝ) := by exact_mod_cast both.1
  have base : ((p.eval x).2.length : ℝ) ≤ (3*C/2)*R :=
    price.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have limit : (z.2.length : ℝ) ≤ (3*C/2)*R := by linarith
  refine ⟨limit,?_⟩
  intro v e q extra
  let d := v * nodes p.base
  have seen : visits p.base x ≤ nodes p.base*((p.eval x).2.length+1) :=
    (Expansion.linear p.base x).trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (p.operation_order x).1.length_le))
  have work : q ≤ d*((p.eval x).2.length+1) + e*(z.2.length+1) := by
    unfold d
    rw [Nat.mul_assoc]
    exact extra.trans (Nat.add_le_add (Nat.mul_le_mul_left _ seen)
      (Nat.mul_le_mul_left e (Nat.le_succ _)))
  have old : ((p.eval x).2.length : ℝ)+1 ≤ (3*C/2+1)*R := by
    rw [add_mul,one_mul]
    exact add_le_add base unit
  have new : (z.2.length : ℝ)+1 ≤ (3*C/2+1)*R := by
    rw [add_mul,one_mul]
    exact add_le_add limit unit
  have bound : (q : ℝ) ≤ (d : ℝ)*(((p.eval x).2.length : ℝ)+1) +
      (e : ℝ)*((z.2.length : ℝ)+1) := by exact_mod_cast work
  rw [Nat.cast_add,add_mul,mul_assoc,Nat.cast_add,add_mul]
  exact add_le_add limit (bound.trans (add_le_add
    (mul_le_mul_of_nonneg_left old (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left new (Nat.cast_nonneg _))))

end GMP.Execution.Code
