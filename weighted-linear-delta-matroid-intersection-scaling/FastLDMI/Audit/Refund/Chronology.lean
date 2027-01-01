import FastLDMI.Audit.Refund.Chips

/-! # Command stream of a burst

The dispatch follows poll and take, with the very same remaining
counter, input, output, and demand mask as Hardware.runBurst. -/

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

variable {I K D P Q : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}


namespace Observe

def record (o : Observe q dev) (L : ℕ) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) :
    ℕ → Finset I → dev.State → List α.Wire → Batch X
  | 0,_,_,_ => .idle X haltTime
  | n+1,E,s,xs =>
    let a := dev.poll M s
    let v := askTime + dispatchTime
    match a.value.1 with
    | none =>
      match xs with
      | [] => (o.poll M s).join (.idle X (v+waitingTime))
      | x::ys =>
        let b := dev.take M s x
        let t := record o L rec M n E b.value.1 ys
        (o.poll M s).join ((o.take M s x).join
          (t.join (.idle X (v+takeTime+dispatchTime))))
    | some (e,y) =>
      let t := record o L rec M (n+1-checkout L E e) (register E e.column) y xs
      (o.poll M s).join (t.join (.idle X
        (v+giveTime+checkTime E e+rec.time e+messageTime e.message)))
termination_by n _ _ _ => n
decreasing_by
  · omega
  · simp only [checkout];split_ifs <;> omega

variable (o : Observe q dev)
    {m : Station.Inbox I K} {s y : dev.State} {e : Pulse I β.Wire}

omit [Fintype I] [DecidableEq K] in
theorem waiting (p : (dev.poll m s).value.1 = none) :
    (o.poll m s).Billed (o.names s) (o.names s) (dev.poll m s).cost := by
  have a := o.polled m s
  simpa only [successor,p] using a

omit [Fintype I] [DecidableEq K] in
theorem sending (p : (dev.poll m s).value.1 = some (e,y)) :
    (o.poll m s).Billed (o.names s) (o.names y) (dev.poll m s).cost := by
  have a := o.polled m s
  simpa only [successor,p] using a

omit [Fintype I] [DecidableEq K] in
theorem equation {f : Batch X} {n : ℕ}
    (h : f.Billed (o.names s) (o.names y) n) :
    Credit.settled (dev.bank s) (dev.bank y) n + dev.bank y = n + dev.bank s := by
  rw [o.cash,o.cash]
  exact Credit.settles h.covers

end Observe

theorem Batch.Billed.move {f : Batch X} {v : Registry q} {n m : ℕ}
    (h : f.Billed u v n) (e : n = m) : f.Billed u v m := e ▸ h

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
