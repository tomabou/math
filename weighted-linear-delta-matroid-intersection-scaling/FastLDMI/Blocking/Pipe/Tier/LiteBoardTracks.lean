import FastLDMI.Blocking.Pipe.Tier.LiteBoard

/-! Erase the chain one physical row band at a time. The child board communicates only through its concrete arrival packets. -/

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
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

abbrev SectionBoard (I X K D : Type) [LinearOrder I] [Field K] :=
  Board I K D (Envelope X I K) (Record I X K)

def trackBoard (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K)
    (μ : List X) (D : Type) (u : TrackList w q L hs) : SectionBoard I X K D :=
  Board.ofRig (trackWires w A D u) (wake w A μ D u) (readTape w A D u)

def joinStage (b : Stage w rq) (A : I → I → K) (μ : List X)
    (v : SectionBoard I X K D) : SectionBoard I X K D :=
  let a := Rig.layer (postTwo b).plain .ordinary v.hardware
  let l := Rig.layer (postOne w).plain .ordinary a
  let r := Rig.layer (deskChip b A).plain .ordinary l
  let j := Rig.layer (frontTwo w).plain .ordinary r
  let i := Rig.layer (frontOne w).plain .ordinary j
  let t := Rig.layer (front w rq A).plain .ordinary i
  let z := Rig.layer (listen b.toLayout w.matrix (reader b) (flags ..)).plain .ordinary t
  let m := use w 0
  let o := enumerate w.plan.row w.H
  let d := start m rq μ
  let f := Sensor.start rq w.H w.plan.base K
  ⟨z,⟨(none,f.value,none,none,d.value,none,none,v.initial.value),
    installCost m rq μ + callWith 2 + o.cost + callWith 4 + v.initial.cost + localOps 8 1 20⟩,
    fun x =>
      let l : Slip I X K := (x.1,x.2.2.2.2.1)
      let u := v.decode x.2.2.2.2.2.2.2
      ⟨(l::u.value.1,u.value.2),u.cost⟩⟩

theorem track_step (A : I → I → K) (μ : List X) (D : Type)
    (b : Stage ((w.atLive L).slab H) rq) (v : TrackList w rq (L \ H) hs) :
    trackBoard w A μ D (.next b v) = joinStage b A μ (trackBoard w A μ D v) := rfl


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

