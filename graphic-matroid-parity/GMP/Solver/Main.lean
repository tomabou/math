import GMP.Cycles
import GMP.Execution.Physical
import GMP.Solver.Input
import GMP.Solver.Scalar

/-!
# The theorem on raw multigraphs, without a matroid predicate

One finite program, one output and one sequence of primitive events.
Both the implementation rules and the evaluator must give this pair.
-/

namespace GMP

open Execution

/-- Uniform existence, termination, acyclicity, maximum cardinality
and the cost bound on the input dimensions. -/
def MainStatement : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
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

theorem main_iff : MainStatement ↔ ScalarTarget := by
  simp only [MainStatement,ScalarTarget,allowance,Instance.Maximum,Instance.Feasible,
    Instance.forest_iff_no_cycle]
  constructor
  · rintro ⟨p,C,pos,execution,ok⟩
    refine ⟨p,C,pos,?_⟩
    intro n m G
    have h := ok n m (encode G).2 (Endpoints.encode_valid G)
    rw [Endpoints.graph_encode] at h
    simp only [execution] at h
    exact h
  rintro ⟨p,C,pos,ok⟩
  refine ⟨p,C,pos,p.executes_iff,?_⟩
  intro n m a h
  have law := ok n m (Endpoints.graph h)
  rw [Endpoints.roundtrip h] at law
  simp only [Code.executes_iff]
  exact law

end GMP
