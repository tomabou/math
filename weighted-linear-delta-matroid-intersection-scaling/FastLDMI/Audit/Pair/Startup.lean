import FastLDMI.Blocking.Pipe.Tier.LiteWarmup

/-! # Making both initialization charges explicit at every level -/

namespace FastLDMI
open LDMI Matrix
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset Micro Arms.Dag
open MM (Result)
open Control
noncomputable section
namespace Pairing

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
set_option maxHeartbeats 290000

variable {I X K D : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
  [Fintype I] [Fintype X]

open Flow Hardware Station

def openLayers (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K)
    (μ : List X) (D : Type) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    MM.Result (trackWires w A D v).State
  | _,_,.last _ _ =>
    let d := enumerate w.plan.row w.sources
    ⟨(none,()),test1 + callWith 2 + d.cost + formNode 4 + produce 2⟩
  | L,H::_,.next _ v =>
    let m := use ((w.atLive L).slab H) 0
    let o := enumerate w.plan.row H
    let a := Sensor.start q H w.plan.base K
    let d := Station.start m q μ
    let t := openLayers w A μ D v
    let clear := m.dex.len*(readNode 2+test1+8*fetch1+8*store1+pass1)
    let stock := m.dia.len*(test1+store1+arith1+pass1)
    ⟨(none,a.value,none,none,d.value,none,none,t.value),
      localOps 24 4 48 + 5*callWith 4 + clear + stock + (a.cost + d.cost) +
        callWith 2 + o.cost + callWith 4 + t.cost + localOps 8 1 20⟩

theorem open_eq (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K)
    (μ : List X) (D : Type) {L : Finset I} {hs : List (Finset I)} (v : TrackList w q L hs) :
    openLayers w A μ D v = Hardware.wake w A μ D v := by
  induction v with
  | last => rfl
  | next _ _ ih =>
    rw [openLayers,Hardware.wake,ih]
    rfl

end Pairing
end
end FastLDMI
