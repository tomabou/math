import FastLDMI.Blocking.Pipe.Tier.LiteDeskOK

/-! Wiring of a row band and of each transfer to the band below. All callback inputs are either public diagonal cells or sealed addresses. -/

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
    {g : Pilot w rq hs} {u : TrackList w rq L hs} {s : Domain I}

def stageWires (b : Stage w rq) (A : I → I → K) (v : Rig I K D (arrival w.matrix X)) :
    Rig I K D (arrival w.matrix X) :=
  let a := Rig.layer (postTwo b) .ordinary v
  let l := Rig.layer (postOne w) .ordinary a
  let r := Rig.layer (deskChip b A) .ordinary l
  let j := Rig.layer (frontTwo w) .ordinary r
  let i := Rig.layer (frontOne w) .ordinary j
  let t := Rig.layer (front w rq A) .ordinary i
  .layer (listen b.toLayout w.matrix (reader b) (flags ..)) .ordinary t

def trackWires (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K) (D : Type) :
    {L : Finset I} → {hs : List (Finset I)} → TrackList w q L hs →
    Rig I K D (arrival w.matrix X)
  | _,_,.last _ a =>
    .layer (listen a w.matrix (sourceMeter (X:=X) a w.plan.row w.sources) (keep ..)) .ordinary .finish
  | _,_,.next b r =>
    let stage := stageWires b A
    stage (trackWires w A D r)

def wheels (A : I → I → K) (g : Pilot w rq hs) (D : Type) :
    Rig I K D (Cable.bare I (Bid D I K)) :=
  .layer (direct (bidsMeter D g.base w.plan.row) (silent ..)) .pair
    (.layer (opening w.matrix (startBids g.base w g.live D)) .ordinary (trackWires w A D g.body))


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

