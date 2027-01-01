import FastLDMI.Blocking.Pipe.Tier.LiteDiagonalStage

/-! Extensionality of all bisection and recovery operations with respect to the current diagonal tiles. -/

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

theorem track_tiles (D : Type) (μ : List X) (r : TrackList w rq L hs)
    (v : ∀ H ∈ hs, block H A = block H B) :
    trackBoard w A μ D r = trackBoard w B μ D r := by
  induction r with
  | last => rfl
  | @next L H hs b r ih =>
    rw [track_step,track_step,ih (fun J h => v J (by simp [h]))]
    exact join_tile b (v H (by simp)) μ _

theorem board_tiles (D : Type) (μ : List X) (g : Pilot w rq hs)
    (v : ∀ H ∈ hs, block H A = block H B) :
    fullBoard A μ g D = fullBoard B μ g D :=
  congrArg (fullFrame g) (track_tiles D μ g.body v)

theorem probe_tiles (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K))
    (v : ∀ H ∈ hs, block H A = block H B) :
    probe A μ g p limit budget xs = probe B μ g p limit budget xs := by
  rw [←board_probe,←board_probe,board_tiles D μ g v]

theorem choice_tiles (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K))
    (v : ∀ H ∈ hs, block H A = block H B) :
    choosePrefix A μ g p storage limit xs = choosePrefix B μ g p storage limit xs := by
  simp only [choosePrefix,probe_tiles μ g p limit _ xs v]

theorem recall_tiles (m : Inbox I K) (xs : List (Bid D I K)) (win : Bool)
    (r : Result (Compact I X K)) (v : ∀ H ∈ hs, block H A = block H B) :
    Recall A μ g m xs win r ↔ Recall B μ g m xs win r := by
  rw [recall_board,recall_board,board_tiles D μ g v]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

