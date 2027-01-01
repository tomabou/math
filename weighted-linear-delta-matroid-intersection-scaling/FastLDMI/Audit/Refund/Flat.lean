import FastLDMI.Audit.Refund.Single

/-! # Installing a row, followed by a merge in the zero case -/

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

def installation (e a : X) (t : K) : Batch X :=
  let y := write s e true
  if t = 0 then
    (y.join (fuse s e a)).join
      (.idle X (callWith 5+test1+callWith 3+localOps 6 0 0))
  else y.join (.idle X (callWith 5+localOps 6 1 0))

theorem install (u : Locker q I K) (e a : X) (x : I → K) (t : K) :
    Covers (installation s e a t) u (Parcel.install u e a x t) := by
  have y := place s u e u.spare.tail x true
  have z := combine s (u.place e u.spare.tail x true).value e a
  unfold Covers at y z
  simp only [Covers,installation,Parcel.install]
  split
  · exact ((y.join z).extend _).move (by dsimp only;omega)
  exact (y.extend _).move (by dsimp only;omega)

def flatEvent (l : Stage w rq) (m : Inbox I K) (u : Locker rq I K)
    (cold : X → Option I) (a b : X) : Batch X :=
  let d := l.delta (peekRow l.area m u cold a) (peekRow l.area m u cold b)
  let v := l.support d.value.2
  let overhead := Parcel.flatOps + d.cost + v.cost
  if v.value = false then (fuse s a b).join (.idle X overhead)
  else (installation s (u.spare.headD a) b d.value.1).join (.idle X overhead)

theorem flatEvent_ok (l : Stage w rq) (m : Inbox I K) (u : Locker rq I K)
    (p : Duty I X K) (cold : X → Option I) (a b : X) :
    Posts (flatEvent s l m u cold a b) u (residentFlat l m u p cold a b) := by
  simp only [flatEvent,residentFlat]
  split
  · exact (combine s u a b).post _ rfl (by dsimp only;omega)
  let d := l.delta (peekRow l.area m u cold a) (peekRow l.area m u cold b)
  exact (install s u (u.spare.headD a) b d.value.2 d.value.1).post _ rfl
    (by dsimp only [d];omega)
end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
