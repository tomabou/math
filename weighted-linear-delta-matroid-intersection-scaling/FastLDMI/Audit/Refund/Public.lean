import FastLDMI.Audit.Refund.Startup

/-! # Exact costs of fresh probe and replay paths on each live registry -/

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

namespace Startup

variable {o : Observe q dev}

/-- The left side measures actual initialization and directory events.
Only the non-directory work of the caller retains its existing charges. -/
def ReceiptOK (a : Startup o) (r : Scratch X) (f : Batch X) (t : dev.State) (n : ℕ) :=
  let i := initial d a.keys a.marks r
  let z := history q i.value f.calls
  Tracks z.value.1 (o.names t) ∧
  z.value.2 = (bills (o.names a.first.value) f.calls).2.1 ∧
  a.other + f.other + (i.events ++ z.events).length + (losses q 0 f.calls).sum =
    a.first.cost + n ∧
  (a.other + f.other + (i.events ++ z.events).length < a.first.cost + n ↔
    1 < q.interval ∧ q.interval ≤ writes f.calls)

theorem probe (a : Startup o) (r : Scratch X) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) (n : ℕ) (E : Finset I) (xs : List α.Wire) :
    let t := runBurst L dev rec M n E a.first.value xs
    a.ReceiptOK r (o.record L rec M n E a.first.value xs) t.value.state t.cost :=
  a.total r (o.record_paid L rec M n E a.first.value xs)

theorem playback (a : Startup o) (r : Scratch X) {M : Station.Inbox I K}
    {xs : List α.Wire} {ys : List β.Wire} {win : Bool} {bill : Spool.Bill I}
    {events : List (StageEvent I α.Wire β.Wire dev.State)} {last : Option dev.State}
    (h : Log (dev.driver M) a.first.value xs ys win bill events last) :
    ∃ t, (∀ z, last = some z → t = z) ∧
      a.ReceiptOK r (o.line M events last) t (dev.lineFee M (events,last)) := by
  obtain ⟨t,g,k⟩ := o.line_paid h
  exact ⟨t,g,a.total r k⟩

end Startup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
