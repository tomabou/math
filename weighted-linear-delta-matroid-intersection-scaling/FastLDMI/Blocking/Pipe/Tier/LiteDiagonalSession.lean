import FastLDMI.Blocking.Pipe.Tier.LiteDiagonalBoard

/-! Recovering the identical result and clock needs only the current diagonal image. The conclusion includes all numeric callback traffic and costs. -/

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
variable {g : Pilot w rq hs} {p p₀ p₁ : Backend I K D}
   {i j n limit budget storage : ℕ} {xs : List (Bid D I K)}
variable {B : I → I → K}

theorem session_tiles (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K)) (z : Artifact D I X K)
    (b : Result (List p.port.Table)) (v : ∀ H ∈ hs, block H A = block H B) :
    Session A μ g p storage limit xs z b ↔ Session B μ g p storage limit xs z b := by
  simp only [Session,choice_tiles μ g p storage limit xs v,Finish,recall_tiles _ _ _ _ v,
    sealResult,warmup_cost]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

