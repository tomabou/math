import FastLDMI.ServiceFees.Calls
import FastLDMI.ClosedCapsule.Source
import FastLDMI.ClosedCapsule.Interpreter
import FastLDMI.WindowSteps.Service
import FastLDMI.Movement.Record

/-! # Pair-preserving edges on branches of the expanded procedures -/

namespace FastLDMI.ChargePairs
open LDMI Gliding Arbor
noncomputable section
set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 440000
set_option linter.unusedSectionVars false

variable {V T W K A : Type} [DecidableEq V] [Field K] {b : ℕ}

section
open ClosedCapsule

theorem replay_tape (v : Axis V) (β : MM.Bank) (h : 0 < b) (t : Tape V K)
    (X : Square V K) :
    play v β h t X = paid (Session.action v β h t X) :=
  openAt_eq v β h X (.replay t)

variable [DecidableEq K]

/-- Recover the full value-time pair, even without assuming the enclosing recursive call. -/
theorem base (v : Axis V) (β : MM.Bank) (h : 0 < b) :
    observe v β h (bottom (K:=K) v β h) = Layering.bottom v β h := rfl

theorem turn (v : Axis V) (β : MM.Bank) (h : 0 < b) (next : Runner V K) :
    observe v β h (switch v β h next) = Layering.switch v β h (observe v β h next) := rfl

theorem descent (v : Axis V) (β : MM.Bank) (h : 0 < b) (next : Runner V K)
    (t : Stride.Board V K) (i r : V) (l : ℤ) (f : V → K) (a : Store V K)
    (refs : List V) :
    interpret (out v β h) (descend v next t i r l f a refs) =
      Layering.cross v (observe v β h next) t i r l f a refs := rfl

end

theorem window (c : WindowSteps.Call A) :
    (WindowSteps.call c).value = c.run.value ∧
    (WindowSteps.Action.sub c).cost = c.run.cost ∧
    (WindowSteps.call c).cost = c.run.cost + 3 :=
  ⟨WindowSteps.call_value c,rfl,WindowSteps.call_cost c⟩

theorem movement [Fintype T] [DecidableEq T] [DecidableEq W] [DecidableEq K] (c : Movement.Routine V T W K A) :
    (Movement.issue c).result = Movement.perform c :=
  congrArg₂ MM.Result.mk rfl (Movement.issue_cost c)

/-- The public named-call evaluator keeps the value in the very pair whose
second field is billed. -/
theorem kept (p : Pulse A) :
    ServiceSteps.pulseResult p = ⟨A,ClosedActions.bill p⟩ ∧
    (ServiceSteps.pulseResult p).2.value = p.val ∧
    (ServiceSteps.pulseResult p).2.cost = p.time :=
  ⟨rfl,rfl,rfl⟩

end
end FastLDMI.ChargePairs
