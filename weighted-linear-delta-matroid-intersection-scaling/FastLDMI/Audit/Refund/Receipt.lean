import FastLDMI.Audit.Refund.Single

/-! # An input may admit neither, one, or both ends of a packet -/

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

def admission (s : Workspace X) (u : Locker q I K) (i : X) : Batch X :=
  if i ∈ u.used then .idle X (localOps 2 1 0)
  else (write s i false).join (.idle X (localOps 4 1 0+callWith 5))

theorem admit (s : Workspace X) (u : Locker q I K) (i : X) (x : I → K) :
    Covers (admission s u i) u (u.admit i x) := by
  simp only [Covers,admission,Locker.admit]
  split
  · exact Batch.billed_idle ..
  have a := place s u i u.spare x false
  unfold Covers at a
  exact (a.extend _).move (by dsimp only;omega)

/-- The second test uses the locker returned by the first admission. -/
def accepts (s : Workspace X) (u : Locker q I K) (j : Packet I X K) : Batch X :=
  let v := u.admit j.a j.x
  ((admission s u j.a).join (admission s v.value j.b)).join
    (.idle X (2*callWith 3+localOps 6 0 0))

theorem packet (s : Workspace X) (u : Locker q I K) (j : Packet I X K) :
    Covers (accepts s u j) u (u.packet j) := by
  have a := admit s u j.a j.x
  have b := admit s (u.admit j.a j.x).value j.b j.y
  unfold Covers at a b
  simp only [Covers,accepts,Locker.packet]
  exact ((a.join b).extend _).move (by omega)

def arrived (s : Workspace X) (u : Locker q I K) (cold : X → Option I) :
    Chit I X K → Batch X
  | .item j _ => (accepts s u j).join
    (.idle X (Parcel.itemTime+(Parcel.register cold u j).cost))
  | _ => .idle X (localOps 8 3 7)

theorem arrival (s : Workspace X) (u : Locker q I K) (cold : X → Option I)
    (ps : List (Option I)) (v : I → I) (t : Chit I X K) :
    Posts (arrived s u cold t) u (Parcel.idle v u cold ps t) := by
  cases t with
  | item j f =>
    exact (packet s u j).post _ rfl (by simp only [Parcel.idle];omega)
  | _ => exact Batch.billed_idle ..

def newMail (s : Workspace X) (u : Locker q I K) (cold : X → Option I)
    (z : Shipment I X K) : Gear I X K → Batch X
  | .idle _ => arrived s u cold z.1
  | _ => .idle X Parcel.verifyOps

theorem deposit (s : Workspace X) (u : Locker q I K) (cold : X → Option I)
    (T : Finset I) (ps : List (Option I)) (z : Shipment I X K) (g : Gear I X K) :
    Posts (newMail s u cold z g) u (Parcel.deposit T u cold ps z g) := by
  cases g with
  | idle => exact arrival ..
  | _ => exact Batch.billed_idle ..

def inbox (w : Zone I X K) (s : Workspace X) (r : Station q I K)
    (z : Shipment I X K) : Batch X :=
  (newMail s r.locker r.cold (protect w.H z) r.gear).join (.idle X inTime)

theorem arrived_input (b : Stage w rq) (s : Workspace X) (r : Station rq I K)
    (z : Shipment I X K) :
    (inbox w s r z).Billed r.locker.names
      (Station.inbound b r z).value.1.locker.names (Station.inbound b r z).cost := by
  have t := deposit s r.locker r.cold w.T r.pending (protect w.H z) r.gear
  unfold Posts at t
  simp only [inbox,Station.inbound]
  exact (t.extend _).move (by omega)

end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
