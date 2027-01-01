import FastLDMI.Audit.IntegralCode.Outer
import FastLDMI.Execution.Full.Erasure

/-!
Integer opcodes at the public boundary. Changing the four programs
preserves the same setup, output, call arguments and complete trace.
The hypotheses of the transfer proof are not part of the execution rule.
-/

namespace FastLDMI.IntegralCode
open Global Global.Concrete LDMI
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 280000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
  {J : IntegerInput n x y K}

/-- Inspect precisely the same execution record as the public theorem. -/
def evaluates (a : IntegerAlgorithm) (h : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a h n x y) : Prop :=
  letI := h.equality
  outer z ((compiled a).pages K n x y) J s (CallTree.forget r.calls) ∧
    CallTree.Sequence (Program.parts r.calls) r.events

theorem evaluates_iff (a : IntegerAlgorithm) (h : ZeroOracle z) (g : IsSkew J)
    (s : LDMI.Result n x y) (r : ExecutionLog a h n x y) :
    evaluates a h J s r ↔ Evaluates a h J s r := by
  letI := h.equality
  exact and_congr_left fun _ => outer_iff (v:=(compiled a).pages K n x y) h g s _

theorem executes_iff (a : IntegerAlgorithm) (h : ZeroOracle z) (g : IsSkew J)
    (s : LDMI.Result n x y) (t : ℕ) :
    Executes a h J s t ↔ ∃ r, evaluates a h J s r ∧ t = r.cost := by
  rw [executes_iff_evaluates a h g]
  exact exists_congr fun r => and_congr_left fun _ => (evaluates_iff a h g s r).symm

end
end FastLDMI.IntegralCode
