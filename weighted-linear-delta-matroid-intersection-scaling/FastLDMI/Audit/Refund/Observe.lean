import FastLDMI.Audit.Refund.Burst
import FastLDMI.Audit.Refund.Replay
import FastLDMI.Audit.Refund.Front
import FastLDMI.Audit.Refund.Desk

/-! # The requests of consecutive bursts -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}
open Finset LDMI Micro Arms.Dag Spool
open Flow Hardware

variable {I K D P Q : Type} [LinearOrder I] [Field K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}

namespace Observe

/-- Each invocation returns exactly the handle from which the next one
starts. This rule can be combined by Batch.Paid.join for any number
of calls, without a condition on the final bank. -/
theorem record_paid (o : Observe q dev) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) (n : ℕ) (E : Finset I) (s : dev.State) (xs : List α.Wire) :
    let t := runBurst L dev rec M n E s xs
    (o.record L rec M n E s xs).Paid (o.names s) (o.names t.value.state) t.cost := by
  obtain ⟨p,b⟩ := o.record_billed L rec M n E s xs
  rw [o.cash,o.cash] at b
  exact ⟨_,p,b⟩

/-- A pause and a subsequent restart may change the inbox, fuel,
and pending input stream. The old handle itself must be carried. -/
theorem resumed (o : Observe q dev) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M N : Station.Inbox I K) (n k : ℕ) (E F : Finset I)
    (s : dev.State) (xs ys : List α.Wire) (p : Tracks c (o.names s)) :
    let a := runBurst L dev rec M n E s xs
    let b := runBurst L dev rec N k F a.value.state ys
    let f := (o.record L rec M n E s xs).join (o.record L rec N k F a.value.state ys)
    let r := history q c f.calls
    Tracks r.value.1 (o.names b.value.state) ∧
    r.value.2 = (bills (o.names s) f.calls).2.1 ∧
    f.other + r.events.length + f.waste q c = a.cost + b.cost ∧
    (f.other + r.events.length < a.cost + b.cost ↔
      1 < q.interval ∧ q.interval ≤ c.edits + writes f.calls) := by
  have a := o.record_paid L rec M n E s xs
  have b := o.record_paid L rec N k F (runBurst L dev rec M n E s xs).value.state ys
  exact (a.join b).total p

end Observe

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
