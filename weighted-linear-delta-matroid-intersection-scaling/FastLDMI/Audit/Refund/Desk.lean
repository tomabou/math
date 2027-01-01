import FastLDMI.Audit.Refund.Receipt
import FastLDMI.Audit.Refund.Render

/-! # Physical station polls and input steps -/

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

open Station
set_option maxRecDepth 2400
set_option synthInstance.maxSize 2200
set_option linter.unusedSectionVars false

namespace Lock
variable (s : Workspace X)

def outgoing (b : Stage w rq) (D : I → I → K) (m : Inbox I K)
    (r : Station rq I K) : Batch X :=
  let t := render s (w:=use (w.granted r.stock) 0) (rq:=rq) (readAt (granted b r.stock) 0)
    D m r.locker r.cold r.pending r.gear
  t.join (.idle X outTime)

theorem desk_poll (b : Stage w rq) (D : I → I → K) (m : Inbox I K)
    (r : Station rq I K) :
    (outgoing s b D m r).Billed r.locker.names
      (successor (deskChip b D) m r).locker.names
      ((deskChip b D).poll m r).cost := by
  simp only [outgoing,successor,deskChip,residentOut]
  cases h : residentSent b D m r with
  | none =>
    have k := silent s (w:=use (w.granted r.stock) 0) (rq:=rq) (readAt (granted b r.stock) 0)
      D m r.locker r.cold r.pending r.gear h
    rw [k]
    exact ((Batch.billed_idle r.locker.names 0).extend outTime).move (Nat.zero_add _)
  | some v =>
    have k := rendered s (w:=use (w.granted r.stock) 0) (rq:=rq) (readAt (granted b r.stock) 0)
      D m r.locker r.cold r.pending r.gear h
    unfold Posts at k
    exact (k.extend outTime).move (Nat.add_comm _ _)
end Lock

/-- Both operations use the real inbox and the station's stored locker.
No assumption is needed about the meaning of a request or its source. -/
def desk (b : Stage w rq) (A : I → I → K)
    (s : Workspace X) : Observe rq (deskChip b A) where
  names r := r.locker.names
  poll := Lock.outgoing s b A
  take _ r z := Lock.inbox w s r z
  cash _ := rfl
  polled M r := Lock.desk_poll s b A M r
  taken _ r z := Lock.arrived_input b s r z

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
