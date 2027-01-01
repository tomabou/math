import FastLDMI.Blocking.Pipe.Tier.LiteWiringArea

/-! Agreement between the compiled flow and the physical band. No input-value equivalences are required across distinct cables. -/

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

variable {lower : Assembly I (Mail X I K)} {v : Rig I K D (arrival w.matrix X)}
   {code : Flow.Script I K D rq.interval rq.term lower.stack}

def wired (b : Stage w rq) (h : block w.H A = w.diag)
    (z : WiringPlan b.area w.matrix rq.interval rq.term code v) :
    WiringPlan b.area w.matrix rq.interval rq.term (launchCode b μ lower code) (stageWires b A v) :=
  let a := WiringPlan.layer (post_two_ok b) (ticketed _) z
  let l := WiringPlan.layer (post_one_ok b.area w rq) (ticketed _) a
  let r := WiringPlan.layer (desk_ok b h) (ticketed _) l
  let j := WiringPlan.layer (second_ok b.area w rq) (ticketed _) r
  let i := WiringPlan.layer (first_ok b.area w rq) (ticketed _) j
  let t := WiringPlan.layer (front_ok b h) (ticketed _) i
  .layer (listen_ok b.toLayout w.matrix (reader b) (flags ..)) (ticketed _) t


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

