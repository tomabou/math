import FastLDMI.Audit.RefundSession.Tour

/-! # All three continuations at a checkpoint are accounted for -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
open LDMI Finset Control Micro Arms.Dag Spool Flow Hardware
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 2800
set_option synthInstance.maxSize 2400

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
variable {I K D P Q : Type} [LinearOrder I] [Field K] [Fintype X]
  {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
  {r : Rig I K D α} {child : Rig I K D β} {tag : Receipt I K D β.Wire}

theorem traceRun_paid (q : Room d) (port : Port I K D) (l cap fuel : ℕ)
    (r : Rig I K D α) (w : Watch q r) (x : r.State) (xs : List α.Wire)
    (C : Finset I) (y : port.Table) (M : Station.Inbox I K) :
    let t := run port l cap fuel r x xs C y M
    let f := traceRun q port l cap fuel r w x xs C y M
    Paid r w f x t.1.value.state t.1.cost := by
  induction fuel generalizing P C y M with
  | zero =>
    cases r with
    | finish => rfl
    | layer dev tag child =>
      dsimp only
      rw [run,traceRun]
      exact Paid.stop _ w x spent
  | succ n ih =>
    cases r with
    | finish => rfl
    | layer dev tag child =>
      let a := runBurst l dev tag M cap C x.1 xs
      let t := port.serve a.value.request y M
      let b := run port l cap n child x.2 a.value.sent a.value.cache t.1.value t.2.value
      have first := w.1.burst_paid l tag M cap C x.1 xs
      have next := ih child w.2 x.2 a.value.sent a.value.cache t.1.value t.2.value
      dsimp only
      rw [run,traceRun]
      dsimp only
      split
      · exact step_paid w x finishHere first next
      have more := ih (.layer dev tag child) w (a.value.state,b.1.value.state)
        a.value.rest b.1.value.cache b.2.1.value b.2.2.value
      exact (step_paid w x resumeHere first next).compose more

theorem traceRun_clock (q : Room d) (port : Port I K D) (l cap fuel : ℕ)
    (r : Rig I K D α) (w : Watch q r) (x : r.State) (xs : List α.Wire)
    (C : Finset I) (y : port.Table) (M : Station.Inbox I K)
    (h : ready r w x) (s : Scratch X) :
    let t := run port l cap fuel r x xs C y M
    let f := traceRun q port l cap fuel r w x xs C y M
    (collect r w f).clock q s = startup r w + t.1.cost :=
  (traceRun_paid q port l cap fuel r w x xs C y M).exact_clock h s

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
