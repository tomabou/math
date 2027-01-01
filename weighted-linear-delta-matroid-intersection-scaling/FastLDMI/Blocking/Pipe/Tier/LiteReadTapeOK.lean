import FastLDMI.Blocking.Pipe.Tier.LiteReadTape

/-! Projection proof for response bits, desk strokes and terminal callbacks. -/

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

theorem tape_match (μ : List X) (D : Type) (u : TrackList w rq L hs)
    (c : common s u) (d : ∀ H ∈ hs, block H A = block H w.matrix)
    (x : Sheet (train w μ u).stack) :
    readTape w A D u ((wiring A μ D u c d).notes x) =
      ⟨capture w μ u x,bottomPrice w μ u x⟩ := by
  induction u with
  | last L a =>
    change a.area = s at c
    subst s
    exact congrArg (fun r : Result (List (Reply I K)) => MM.Result.mk ([],r.value) r.cost)
      (keep_match w.plan.row w.sources x.1.1)
  | @next L H hs b u ih =>
    have ⟨ha,hu⟩ := c
    subst s
    let rest := (portion b μ (train w μ u) x).2
    let z := wiring A μ D u hu (fun J h => d J (by simp [h]))
    let mk := fun (l : List Bool) (r : Result (Record I X K)) =>
        MM.Result.mk (((l,x.2.2.2.2.1.1.flatMap (Station.mark b))::r.value.1),r.value.2) r.cost
    exact congrArg₂ mk (flags_match x.1.1) (ih hu (fun J h => d J (by simp [h])) rest)

theorem reports_match (μ : List X) (D : Type) (g : Pilot w rq hs)
    (c : common g.base.area g.body) (d : ∀ H ∈ hs, block H A = block H w.matrix)
    (x : Sheet (engine μ g D).stack) :
    readReports A g D ((together A μ D g c d).notes x) =
      ⟨saved μ g D x,bottomPrice w μ g.body x.2.2+closeBuffers hs.length⟩ :=
  congrArg₂ (fun (l : List Bool) (r : Result (Record I X K)) =>
      MM.Result.mk (Compact.mk l r.value.1 r.value.2) (r.cost+closeBuffers hs.length))
    (flags_match x.2.1.1) (tape_match μ D g.body c d x.2.2)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

