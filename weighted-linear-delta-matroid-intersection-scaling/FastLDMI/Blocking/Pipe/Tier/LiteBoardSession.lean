import FastLDMI.Blocking.Pipe.Tier.LiteBoardProbe

/-! The full execution relation is invariant under erasure of every hidden matrix handle. This is an equivalence for any provider, independent of its semantic contract. -/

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

theorem recall_board (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (m : Inbox I K) (xs : List (Bid D I K)) (win : Bool) (r : Result (Compact I X K)) :
    Recall A μ g m xs win r ↔ (fullBoard A μ g D).Read m xs win r :=
  (Board.read_iff (wheels A g D) (warmup A μ g D) (readReports A g D) m xs win r).symm

theorem scrub_recall (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (m : Inbox I K) (xs : List (Bid D I K)) (win : Bool) (r : Result (Compact I X K)) :
    Recall A μ (scrubPilot g) m xs win r ↔ Recall A μ g m xs win r := by
  rw [recall_board,recall_board,scrub_full]

theorem scrub_warm (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) :
    (warmup A μ (scrubPilot g) D).cost = (warmup A μ g D).cost :=
  congrArg (fun x => x.initial.cost) (scrub_full A μ g D)

theorem scrub_session (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K)) (z : Artifact D I X K)
    (b : Result (List p.port.Table)) :
    Session A μ (scrubPilot g) p storage limit xs z b ↔ Session A μ g p storage limit xs z b := by
  simp only [Session,scrub_choice,Finish,scrub_recall,sealResult,scrub_warm]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

