import FastLDMI.Blocking.Pipe.Tier.LiteBoardSession

/-! The matrix-free board can be assembled directly from public layout information, without first building the annotated version. -/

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

theorem scrub_cast {L J : Finset I} {hs : List (Finset I)} (k : L = J)
    (u : TrackList w rq L hs) :
    scrub w (k ▸ u : TrackList w rq J hs) = (k ▸ scrub w u : TrackList (use w 0) rq J hs) := by
  subst J
  rfl

theorem scrub_line (a : Layout I rq) (e : w.flag = true) (n : ℕ)
    (j : n ≤ rq.interval) :
    scrub w (lineUp w a e n j) = lineUp (use w 0) (q:=rq) a e n j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lineUp,lineUp,scrub]
    simp only [scrub_cast,ih]
    rfl

theorem scrub_assemble (a : Layout I rq) (h : w.live = a.area.live) (e : w.flag = true) :
    scrubPilot (assemble a h e) = assemble (w:=use w 0) (rq:=rq) a h e := by
  simp only [scrubPilot,assemble,scrub_cast,scrub_line]


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

