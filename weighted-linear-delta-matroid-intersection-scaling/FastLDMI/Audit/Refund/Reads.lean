import FastLDMI.Audit.Refund.Single

/-! # The two proxy queries in choose and the optional one in walk -/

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

def start (c : Machine I X) (p : Duty I X K) : Batch X :=
  let x := Batch.one (.find p.scene.left) s
  let y := Batch.one (.find (p.scene.right c)) s
  (x.join y).join (.idle X (localOps 25 12 6 + 2*directKey + 2*callWith 2 +
    3*formNode 4 + formNode 8 + 2*push1))

theorem select_start (c : Machine I X) (u : Locker q I K)
    (p : Duty I X K) (cold : X → Option I) :
    Posts (start s c p) u (Parcel.choose c u p cold) := by
  have h := (Batch.find u.names p.scene.left s).join
    (Batch.find u.names (p.scene.right c) s)
  simp only [Posts,Parcel.choose,Locker.proxy,start]
  split_ifs <;> exact (h.extend _).move (by omega)

def walking (w : Zone I X K) (u : Locker q I K) (ps : List (Option I)) (e : X)
    (x : I → K) : Batch X :=
  let a := seek (Parcel.deck w.plan u e) u.index (weak w.plan w.matrix x (ps.headD none))
  match a.value with
  | none => .idle X (Parcel.walkTime+a.cost+callWith 1+u.bump.cost)
  | some i =>
    (Batch.one (.find (w.plan.ord (w.plan.base i))) s).join
      (.idle X (Parcel.walkTime+a.cost+callWith 2+localOps 10 1 4))

theorem walk (w : Zone I X K) (u : Locker q I K) (p : Duty I X K)
    (cold : X → Option I) (ps : List (Option I)) (sk : Bool) (e : X)
    (tag : Option X) (x : I → K) (h : Hook I X K) :
    Posts (walking s w u ps e x) u (Parcel.walk w u p cold ps sk e tag x h) := by
  simp only [Posts,walking,Parcel.walk,Locker.proxy]
  cases v : (seek (Parcel.deck w.plan u e) u.index (weak w.plan w.matrix x (ps.headD none))).value with
  | none => exact Batch.billed_idle u.names _
  | some i =>
    dsimp only
    exact ((Batch.find u.names (w.plan.ord (w.plan.base i)) s).extend _).move (by omega)

end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
