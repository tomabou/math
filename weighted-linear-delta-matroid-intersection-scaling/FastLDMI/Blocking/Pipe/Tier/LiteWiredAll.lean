import FastLDMI.Blocking.Pipe.Tier.LiteWired

/-! Aligned consecutive bands, pair ingress and final source sink. -/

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

def wiring (A : I → I → K) (μ : List X) (D : Type) (u : TrackList w rq L hs)
    (c : common s u) (d : ∀ H ∈ hs, block H A = block H w.matrix) :
    WiringPlan s w.matrix rq.interval rq.term (trainCode w μ D u) (trackWires w A D u) := by
  induction u with
  | last L a =>
    change a.area = s at c
    subst s
    exact .layer (listen_ok a w.matrix (sourceMeter a w.plan.row w.sources) (keep ..))
      (ticketed _) .finish
  | @next L H hs b u ih =>
    have ⟨ha,hu⟩ := c
    subst s
    exact wired b (d H (by simp)) (ih hu (fun J h => d J (by simp [h])))

def together (A : I → I → K) (μ : List X) (D : Type) (g : Pilot w rq hs)
    (c : common g.base.area g.body) (d : ∀ H ∈ hs, block H A = block H w.matrix) :
    WiringPlan g.base.area w.matrix rq.interval rq.term (compiled μ g D) (wheels A g D) :=
  .layer (direct_ok g.base.area w.matrix (bidsMeter D g.base w.plan.row) (silent ..))
    ticketPair
    (.layer (opening_ok g.base.area w.matrix (startBids g.base w g.live D))
      (ticketed _) (wiring A μ D g.body c d))


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

