import FastLDMI.Blocking.Pipe.Tier.LiteReleaseOK

/-! The front uses only the authenticated tile. A nonempty invoice is reflected on exactly the same outbound pulse. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Hardware

open Station

theorem process_static (w : Zone I X K) (h : block w.H A = w.diag)
    (c : I → I) (z : Registry q) (g : Cue I X K) :
    Sensor.process (use w A) c z g = Sensor.process w c z g := by
  have v : (use w A).diag = w.diag := h
  cases g with
  | idle | notify | root => rfl
  | look =>
    simp only [Sensor.process,Sensor.look,v]
    rfl
  | back a t =>
    cases t <;> simp only [Sensor.process,Sensor.back,v] <;> rfl

def front (w : Zone I X K) (rq : Room w.plan.slot) (A : I → I → K) :
    Chip I K (Cable.bare I (Packet I X K)) (initial I X K) where
  State := Sensor rq I K
  Note := Unit
  bank s := s.gate.credit
  poll _ s :=
    let a := (Sensor.device (use w A) rq).poll s
    ⟨(a.value,[]),a.cost⟩
  take _ s x :=
    let a := (Sensor.device (use w 0) rq).input s x
    ⟨(a.value,[]),a.cost⟩

theorem front_poll (h : block w.H A = w.diag) (rq : Room w.plan.slot)
    (M : Inbox I K) (s : Sensor rq I K) :
    (front w rq A).poll M s =
      let y := (Sensor.device w rq).poll s
      ⟨(y.value,[]),y.cost⟩ := by
  simp only [front,Sensor.device,process_static w h]

theorem aligned_front {s r : Sensor rq I K} {e : Pulse I (Shipment I X K)}
    (h : (Sensor.device w rq).driver s = .give e r) :
    (initial I X K).aligned (e.bill.stock C) e e := by
  refine ⟨rfl,rfl,?_⟩
  cases j : e.message with
  | none => exact .none
  | some x => exact .some ⟨rfl,Credit.raw_paid h (Option.mem_def.mpr j)⟩


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

