import FastLDMI.Blocking.Pipe.Tier.LiteWarmup

/-! A restart carries no unbilled directory credit. This includes both live registries at every nonterminal band. -/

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

theorem stage_zero (b : Stage w rq) (A : I → I → K) (μ : List X)
    (v : Rig I K D (arrival w.matrix X)) (t : v.State) :
    (stageWires b A v).balance
      (none,(Sensor.start rq w.H w.plan.base K).value,none,none,
       (start (use w 0) rq μ).value,none,none,t) =
      v.balance t := by
  change 0 + ((Sensor.start rq w.H w.plan.base K).value.gate.credit +
    (0 + (0 + (Station.balance (start (use w 0) rq μ).value + (0 + (0 + v.balance t)))))) = _
  rw [Credit.sensor_start,fresh_balance (use w 0) rq μ]
  simp

theorem wake_zero (A : I → I → K) (μ : List X) (D : Type) (v : TrackList w rq L hs) :
    (trackWires w A D v).balance (wake w A μ D v).value = 0 := by
  induction v with
  | last => rfl
  | next b v ih => exact (stage_zero b A μ _ _).trans ih

theorem warmup_zero (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) :
    (wheels A g D).balance (warmup A μ g D).value = 0 :=
  (congrArg (fun n => 0+(0+n)) (wake_zero A μ D g.body)).trans (by rfl)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

