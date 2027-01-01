import FastLDMI.Blocking.Pipe.Tier.LiteWiredAll

/-! Physical reset of a trial. All initially cold base entries are replaced by zero handles. The structural pages may be shared. -/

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

def wake (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K) (μ : List X) (D : Type) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    Result (trackWires w A D v).State
  | _,_,.last _ _ =>
    let d := enumerate w.plan.row w.sources
    ⟨(none,()),test1 + callWith 2 + d.cost + formNode 4 + produce 2⟩
  | L,H::_,.next b v =>
    let m := use ((w.atLive L).slab H) 0
    let o := enumerate w.plan.row H
    let a := Sensor.start q H w.plan.base K
    let d := start m q μ
    let t := wake w A μ D v
    ⟨(none,a.value,none,none,d.value,none,none,t.value),
      installCost m q μ + callWith 2 + o.cost + callWith 4 + t.cost + localOps 8 1 20⟩

def warmup (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) :
    Result (wheels A g D).State :=
  let t := wake w A μ D g.body
  ⟨(none,(0,none),t.value),callWith 3+t.cost+localOps 6 1 10⟩

theorem wake_cost (A : I → I → K) (μ : List X) (D : Type) (v : TrackList w rq L hs) :
    (wake w A μ D v).cost = (trainStart w μ v).cost := by
  induction v with
  | last => rfl
  | next b v ih => simp only [wake,trainStart,ih,installCost,pack_start];rfl

theorem warmup_cost (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) :
    (warmup A μ g D).cost = (boot μ g D).cost := by
  simp only [warmup,boot,wake_cost]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

