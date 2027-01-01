import FastLDMI.Execution.Number.Setup

/-! Return value, event order and additive charge across both numerical programs and the transfer to the physical controller. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
open Global
variable {D n x y N C : ℕ}

theorem preparation_trace (D n x y : ℕ) :
    let d := runSizing n x y
    let r := runLimits d.value.2.2 D 300
    (enterProgram D n x y).value = r.value ∧
    (enterProgram D n x y).events =
      ((d.events ++ [Event.load,Event.load]) ++ [Event.jump] ++ r.events) ++ [Event.jump] :=
  ⟨rfl,rfl⟩

theorem preparation_work (D n x y : ℕ) :
    let d := runSizing n x y
    let r := runLimits d.value.2.2 D 300
    (enterProgram D n x y).events.length = d.events.length + 2 + 1 + r.events.length + 1 := by
  rw [(preparation_trace D n x y).2]
  simp only [List.length_append,List.length_cons,List.length_nil]

end FastLDMI.Steps
