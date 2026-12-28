import GMP.Constants.Rewrite
import GMP.Constants.Guards
import GMP.Solver.Overhead

/-!
# A single guarded solver using only zero and one as index literals

The initializer, guard code and append loops are part of the one
executed program. Its coefficient is uniform over the original inputs.
A fixed amount of routing work per structural visit can also be paid.
-/

namespace GMP

open Execution Execution.Expansion Execution.Constants

def UnitLiteralStatement : Prop :=
  ∃ p : GraphicCode, literals p = [] ∧ p.noFill = true ∧ (∀ x, p.Defined x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x z, p.Executes x z ↔ p.eval x = z) ∧
    ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
      ∃! z : Log (Array Bool), p.Executes (n,a) z ∧
        z.1.size = m ∧
        (let G := Endpoints.graph h
         let J := decode m z.1
         ¬G.HasCycle (Instance.positions J) ∧
           ∀ K, ¬G.HasCycle (Instance.positions K) → K.card ≤ J.card) ∧
        (z.2.length : ℝ) ≤ C * (if n = 0 then 1 else
          (n : ℝ) + (m : ℝ) * Real.sqrt n * Real.log (2 * (n : ℝ))) ∧
        ∀ v e q : ℕ, q ≤ v*visits p.base (n,a) + e*z.2.length →
          ((z.2.length+q : ℕ) : ℝ) ≤
            (C + ((v*nodes p.base+e : ℕ) : ℝ)*(C+1))*allowance n m

theorem unit_literals_of_main (h : MainStatement) : UnitLiteralStatement := by
  obtain ⟨p,C,pos,execution,spec⟩ := h
  obtain ⟨q,clean,log⟩ := eliminate p
  let A : ℝ := (initial (literals p)).length
  have nn : 0 ≤ A := Nat.cast_nonneg _
  refine ⟨q.explicit,guarded_body q clean,q.explicit_noFill,fun x => (q.explicit_spec x).1,
    5*(A+C),mul_nonneg (by norm_num) (add_nonneg nn pos),q.explicit.executes_iff,?_⟩
  intro n m a valid
  have ok := spec n m a valid
  simp only [execution] at ok
  obtain ⟨_,⟨rfl,size,best,price⟩,_⟩ := ok
  change ((p.eval (n,a)).2.length : ℝ) ≤ C * allowance n m at price
  have unit : 1 ≤ allowance n m := by
    by_cases zero : n = 0
    · simp [allowance,zero]
    have hn := Nat.pos_of_ne_zero zero
    rw [allowance_pos hn]
    exact le_trans (by exact_mod_cast hn) (Time.target_ge_vertices hn m)
  obtain ⟨_,same,rate⟩ := q.explicit_spec (n,a)
  have paid : ((q.explicit.eval (n,a)).2.length : ℝ) ≤ 5*(A+C)*allowance n m := by
    rw [mul_assoc]
    refine le_trans (b := (5:ℝ)*((q.eval (n,a)).2.length:ℝ))
      (by exact_mod_cast rate) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [log]
    simp only [List.length_append,Nat.cast_add,add_mul]
    exact add_le_add (le_mul_of_one_le_right nn unit) price
  have run := (q.explicit.executes_iff (n,a) _).mpr rfl
  refine ⟨q.explicit.eval (n,a),⟨run,?_,?_,paid,q.explicit.surcharge run unit paid⟩,
    fun _ hy => ((q.explicit.executes_iff _ _).mp hy.1).symm⟩
  · rw [same,log]
    exact size
  rw [same,log]
  exact best

end GMP
