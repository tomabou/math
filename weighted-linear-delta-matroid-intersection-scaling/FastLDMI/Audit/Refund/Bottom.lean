import FastLDMI.Audit.Refund.Single

/-! # The write on reaching the bottom of a branch -/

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

def lowEvent (b : Stage w rq) (u : Locker rq I K) (p : Duty I X K)
    (cold : X → Option I) (l : Mini I K) (a : X) : Batch X :=
  let x := b.wipe l.right.bits l.x
  let y := b.support x.value
  let t := callWith 3+callWith 2+x.cost+y.cost+localOps 18 6 12+push1
  if y.value = false then .idle X t
  else
    let e := u.spare.headD a
    let z := u.place e u.spare.tail x.value false
    let v := Parcel.orient w.plan z.value p (warm cold e) e (w.plan.ord l.j)
      (.wipe (some (e,x.value)))
    (write s e false).join (.idle X (t+callWith 5+store1+formNode 4+callWith 7+v.cost))

theorem low (b : Stage w rq) (u : Locker rq I K) (p : Duty I X K)
    (cold : X → Option I) (l : Mini I K) (a : X) :
    Posts (lowEvent s b u p cold l a) u (Parcel.low b u p cold l a) := by
  simp only [lowEvent,Parcel.low]
  split
  · exact Batch.billed_idle ..
  exact (place s u (u.spare.headD a) u.spare.tail
    (b.wipe l.right.bits l.x).value false).post _ rfl (by dsimp only;omega)

def baseEvent (b : Stage w rq) (m : Inbox I K) (u : Locker rq I K)
    (p : Duty I X K) (cold : X → Option I) : Batch X :=
  match p.scene with
  | .root j =>
    let x := peekRow b.area m u cold j.a
    let t := lastPair w.plan.row w.H x x
    .idle X (callWith 4+t.cost+localOps 12 3 14+push1)
  | .inner l a => lowEvent s b u p cold l a

theorem bottom (b : Stage w rq) (m : Inbox I K) (u : Locker rq I K)
    (p : Duty I X K) (cold : X → Option I) :
    Posts (baseEvent s b m u p cold) u (residentLow b m u p cold) := by
  simp only [baseEvent,residentLow]
  cases h : p.scene with
  | root j => exact Batch.billed_idle ..
  | inner l a => exact low s b u p cold l a
end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
