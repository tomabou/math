import FastLDMI.Execution.Number.Correct
import FastLDMI.Numeric.Dispatch.Core

/-! Recover the numerical dispatcher by observing the returned data and event count. This conversion adds no events. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Evaluation
variable {A B : Type} {m n t : ℕ}

def Evaluation.numberValue (p : Evaluation B) : Dispatch.Value B :=
  ⟨p.value,p.events.length⟩

variable {f : A → B}

theorem number_dispatch (p : Prog f) (x : A) :
    (runProg p x).Emits (Dispatch.eval p x).out (Dispatch.eval p x).ticks :=
  prog_exact p x

theorem number_dispatch_eq (p : Prog f) (x : A) :
    (runProg p x).numberValue = Dispatch.eval p x := by
  have h := prog_exact p x
  rw [Evaluation.numberValue,h.1,h.2]
  rfl

end FastLDMI.Steps
