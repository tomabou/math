import GMP.Solver.Main
import GMP.Execution.Append

/-!
# Explicit domain checks and incremental initialization

Every dense array starts empty and grows by appending its rows.
Every execution, even on malformed input, uses nonzero divisors and
makes in-range ordinary reads and writes. The sparse library has
its own implementation by guarded instructions.
-/

namespace GMP

open Execution

def GuardedStatement : Prop :=
  ∃ p : GraphicCode, p.noFill = true ∧ (∀ x, p.Defined x) ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ x z, p.Executes x z ↔ p.eval x = z) ∧
    ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
      ∃! z : Log (Array Bool), p.Executes (n,a) z ∧
        z.1.size = m ∧
        (let G := Endpoints.graph h
         let J := decode m z.1
         ¬G.HasCycle (Instance.positions J) ∧
           ∀ K, ¬G.HasCycle (Instance.positions K) → K.card ≤ J.card) ∧
        (z.2.length : ℝ) ≤ C * (if n = 0 then 1 else
          (n : ℝ) + (m : ℝ) * Real.sqrt n * Real.log (2 * (n : ℝ)))

theorem guarded_iff : GuardedStatement ↔ MainStatement := by
  constructor
  · rintro ⟨p,_,_,spec⟩
    exact ⟨p,spec⟩
  rintro ⟨p,C,pos,execution,spec⟩
  refine ⟨p.explicit,p.explicit_noFill,fun x => (p.explicit_spec x).1,
    5*C,mul_nonneg (by norm_num) pos,p.explicit.executes_iff,?_⟩
  intro n m a h
  have ok := spec n m a h
  simp only [execution] at ok
  simp only [Code.executes_iff]
  obtain ⟨_,⟨rfl,len,best,cost⟩,_⟩ := ok
  obtain ⟨_,same,rate⟩ := p.explicit_spec (n,a)
  refine ⟨p.explicit.eval (n,a),?_,fun _ hx => hx.1.symm⟩
  refine ⟨rfl,?_,?_,?_⟩
  · rw [same,len]
  · rw [same]
    exact best
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by norm_num : (0 : ℝ) ≤ 5))
  exact_mod_cast rate

end GMP

