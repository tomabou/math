import FastLDMI.Audit.Refund.Single
import FastLDMI.Blocking.Pipe.Tier.LiteSensorOK

/-! # The sensor only fuses on notification of two distinct live keys -/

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

def sensorPoll (w : Zone I X K) (s : Workspace X) (r : Sensor q I K) : Batch X :=
  let z := r.gate
  let d := localOps 8 5 2 + callWith 5
  match r.task with
  | .notify j =>
    let fee := localOps 8 2 4 + 2*directKey + Sensor.sendTime
    if z.key j.a = z.key j.b then .idle X (d+fee)
    else
      let x := Page.load (entries w.plan.row w.H) j.x
      let y := Page.load (entries w.plan.row w.H) j.y
      (Batch.one (.fuse j.a j.b) s).join (.idle X
        (d+fee+callWith 3+2*callWith 2+x.cost+y.cost+2*w.H.card*directRow+
          localOps 5 0 4))
  | _ => .idle X (d+(Sensor.process w r.color z r.task).cost)

theorem sensor_poll (A : I → I → K) (s : Workspace X) (M : Inbox I K)
    (r : Sensor rq I K) :
    (sensorPoll (use w A) s r).Billed r.gate
      (successor (Hardware.front w rq A) M r).gate
      ((Hardware.front w rq A).poll M r).cost := by
  obtain ⟨c,z,g⟩ := r
  cases g with
  | idle => exact Batch.billed_idle ..
  | notify j =>
    simp only [sensorPoll,successor,Hardware.front,Sensor.device,Sensor.process,Sensor.notify]
    by_cases e : z.key j.a = z.key j.b
    · simp only [if_pos e]
      exact Batch.billed_idle ..
    simp only [if_neg e]
    exact ((Batch.fuse z j.a j.b s).extend _).move (by omega)
  | root x y =>
    simp only [sensorPoll,successor,Hardware.front,Sensor.device,Sensor.process,Sensor.root]
    split <;> exact Batch.billed_idle ..
  | look a b =>
    simp only [sensorPoll,successor,Hardware.front,Sensor.device,Sensor.process,Sensor.look]
    split <;> exact Batch.billed_idle ..
  | back a b => cases b <;> exact Batch.billed_idle ..

end Lock

/-- Works on arbitrary input, without an authorization predicate. -/
def sensor (w : Zone I X K) (q : Room w.plan.slot) (A : I → I → K)
    (s : Workspace X) : Observe q (Hardware.front w q A) where
  names r := r.gate
  poll _ r := Lock.sensorPoll (use w A) s r
  take _ _ _ := .idle X (localOps 4 0 6)
  cash _ := rfl
  polled M r := Lock.sensor_poll A s M r
  taken _ _ _ := Batch.billed_idle ..

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
