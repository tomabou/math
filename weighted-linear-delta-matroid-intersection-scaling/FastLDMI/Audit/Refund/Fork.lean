import FastLDMI.Audit.Refund.Single

/-! # The write at a fork -/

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

def branchEvent (b : Stage w rq) (u : Locker rq I K) (p : I → I)
    (k : I) : Scene I X K → Batch X
  | .root j =>
    let r := b.residual j.x j.y k
    let l := Mini.enter w.H p r.value k
    let fields := localOps 28 7 7 + 3*directRow + 5*formNode 5 + push1 + 3*callWith 5
    (write s (u.spare.headD j.a) false).join
      (.idle X (fields + r.cost + l.cost + store1))
  | .inner l a =>
    let x := b.wipe l.right.bits l.x
    let y := w.paid l.j
    let r := b.residual x.value y k
    let v := Mini.first w.H w.paid p l k r.value
    let work := Parcel.sideOps + x.cost + r.cost + v.cost
    if y k = 0 then .idle X work
    else (write s (u.spare.headD a) false).join (.idle X work)

theorem branch (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (p : Duty I X K) (k : I) :
    Posts (branchEvent s b u p.color k p.scene) u (Parcel.branch b u cold p k) := by
  simp only [Parcel.branch]
  cases h : p.scene with
  | root j =>
    simp only [branchEvent]
    exact (place s u (u.spare.headD j.a) u.spare.tail
      (b.residual j.x j.y k).value false).post _ rfl (by simp only [Parcel.rootFork];omega)
  | inner l a =>
    simp only [branchEvent,Parcel.sideFork]
    split
    · exact Batch.billed_idle ..
    exact (place s u (u.spare.headD a) u.spare.tail
      (b.residual (b.wipe l.right.bits l.x).value (w.paid l.j) k).value false).post _ rfl
      (by dsimp only;omega)
end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
