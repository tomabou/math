import GMP.Goal
import GMP.Execution.Erase

/-!
# Explicit scalar execution of graphic matroid parity

The operation stream is part of the semantics, never an additional
working array in the algorithm. Relating the two statements at the
existential level keeps the procedure and the constant uniform over all
dimensions and all choices of endpoints.
-/

namespace GMP

open Execution

abbrev GraphicProcedure := Procedure (ZMod 2) Input (Array Bool)

/-- The total charge is the length of the trace of the very execution
that returned the optimal mask. -/
def TraceTarget : Prop :=
  ∃ p : GraphicProcedure, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
      ∃! z : Log (Array Bool), p.eval (encode G) = z ∧ z.1.size = m ∧
        G.Maximum (decode m z.1) ∧
        (z.2.length : ℝ) ≤ C * (if n = 0 then 1 else
          (n : ℝ) + m * Real.sqrt n * Real.log (2 * (n : ℝ)))

theorem trace_iff : Target ↔ TraceTarget := by
  constructor
  · rintro ⟨p,solved⟩
    obtain ⟨q,same⟩ := Execution.traces p
    obtain ⟨C,nn,valid⟩ := (solves_iff p).mp solved
    refine ⟨q,C,nn,?_⟩
    intro n m G
    have law := valid n m G
    rw [← same] at law
    exact ⟨_,⟨rfl,law⟩,fun _ h => h.1.symm⟩
  · rintro ⟨q,C,nn,valid⟩
    let p : Solver := ⟨q.measured,q.sound⟩
    refine ⟨p,(solves_iff p).mpr ⟨C,nn,?_⟩⟩
    intro n m G
    obtain ⟨_,⟨rfl,ok⟩,_⟩ := valid n m G
    exact ok

/-- The two cost accounts can be required simultaneously, with
pointwise equality on every raw input, even outside the specification. -/
theorem same_execution (ok : Target) :
    ∃ (p : Solver) (q : GraphicProcedure), Solves p ∧
      ∀ x, p.run x = ((q.eval x).1,(q.eval x).2.length) := by
  obtain ⟨p,solved⟩ := ok
  obtain ⟨q,h⟩ := Execution.traces p
  exact ⟨p,q,solved,fun x => (h x).symm⟩

end GMP
