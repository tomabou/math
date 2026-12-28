import GMP.Simplified.Scalar
import GMP.Bounded.Solver

/-!
# Paying for the fixed initialization on the simplified bound

The allowance is at least one even when the original graph is empty.
This lets us use the same constant for both estimates after preparing
the literals and inserting the guards and append loops.
-/

namespace GMP.Simplified

open Execution Execution.Constants

theorem prepare {p : GraphicCode} {C : ℝ} (nn : 0 ≤ C) (valid : Priced p C) :
    ∃ q : GraphicCode, literals q = [] ∧ q.noFill = true ∧
      (∀ x, q.Defined x) ∧ ∃ D, 0 ≤ D ∧ Priced q D := by
  obtain ⟨q,clean,log⟩ := eliminate p
  let A : ℝ := (initial (literals p)).length
  have pos : 0 ≤ A := Nat.cast_nonneg _
  refine ⟨q.explicit,guarded_body q clean,q.explicit_noFill,fun x => (q.explicit_spec x).1,
    5*(A+C),mul_nonneg (by norm_num) (add_nonneg pos nn),?_⟩
  intro n m G
  obtain ⟨size,best,price⟩ := valid G
  obtain ⟨_,same,limit⟩ := q.explicit_spec (encode G)
  refine ⟨?_,?_,?_⟩
  · rw [same,log]
    exact size
  · rw [same,log]
    exact best
  rw [mul_assoc]
  refine le_trans (b := (5:ℝ)*((q.eval (encode G)).2.length:ℝ))
    (by exact_mod_cast limit) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [log]
  simp only [List.length_append,Nat.cast_add,add_mul]
  exact add_le_add (le_mul_of_one_le_right pos (one_le G)) price

end GMP.Simplified
