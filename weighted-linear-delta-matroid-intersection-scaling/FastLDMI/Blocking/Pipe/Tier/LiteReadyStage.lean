import FastLDMI.Blocking.Pipe.Tier.LiteWakeCash

/-! The simulation invariant starts at empty grants and empty outstanding address lists. -/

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

variable {lower : Assembly I (Mail X I K)} {v : Rig I K D (arrival w.matrix X)}
   {code : Flow.Script I K D rq.interval rq.term lower.stack}

theorem stage_ready (b : Stage w rq) (h : block w.H A = w.diag)
    (z : WiringPlan b.area w.matrix rq.interval rq.term code v)
    (l : Scheme w.T w.H w.plan.base w.matrix) (o : StrictAnti w.plan.ord)
    {t : v.State} (r : z.Ready ∅ lower.init t) :
    (wired (μ:=μ) b h z).Ready ∅ (Station.launch b μ lower).init
      (none,(Sensor.start rq w.H w.plan.base K).value,none,none,
        (start (use w 0) rq μ).value,none,none,t) := by
  refine ⟨rfl,rfl,.none,.none,⟨Authorized.initial l o _ _,?_⟩,.none,.none,r⟩
  exact congrArg MM.Result.value (pack_start w rq μ)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

