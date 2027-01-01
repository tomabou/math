import FastLDMI.Blocking.Pipe.Tier.LiteBoardTracks

/-! Each physical device is unchanged by deleting the entire hidden matrix. Only its explicit diagonal argument and the resident inbox may influence work. -/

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

theorem post_two_blind (b : Stage w rq) :
    (postTwo (readAt b 0)).plain = (postTwo b).plain := rfl

theorem post_one_blind (w : Zone I X K) :
    (postOne (use w 0)).plain = (postOne w).plain := by
  have h : (postOne (use w 0)).poll = (postOne w).poll := by
    funext m x
    cases x <;> rfl
  exact congrArg (fun f => Chip.mk (α:=Cable.bare I (Dispatch X I K))
      (β:=Cable.bare I (Dispatch X I K)) (Option (Dispatch X I K)) Unit
      (fun _ => 0) f (postOne w).take) h

theorem desk_blind (b : Stage w rq) (A : I → I → K) :
    (deskChip (readAt b 0) A).plain = (deskChip b A).plain := by
  have h : residentOut (readAt b 0) A = residentOut b A := by
    funext m x
    have j : residentSent (readAt b 0) A m x = residentSent b A m x := rfl
    simp only [residentOut,j]
    cases residentSent b A m x <;> rfl
  exact congrArg (fun f => Chip.mk (α:=Cable.bare I (Shipment I X K))
      (β:=Cable.bare I (Dispatch X I K)) (Station rq I K) (Stroke I X K)
      Station.balance f (deskChip b A).take) h

theorem front_two_blind (w : Zone I X K) :
    (frontTwo (use w 0)).plain = (frontTwo w).plain := rfl

theorem front_one_blind (w : Zone I X K) :
    (frontOne (use w 0)).plain = (frontOne w).plain := rfl

theorem front_blind (w : Zone I X K) (rq : Room w.plan.slot) (A : I → I → K) :
    (front (use w 0) rq A).plain = (front w rq A).plain := rfl

theorem listener_blind (b : Stage w rq) :
    (listen b.toLayout (0 : I → I → K) (reader (readAt b 0)) (flags ..)).plain =
      (listen b.toLayout w.matrix (reader b) (flags ..)).plain := rfl


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

