import FastLDMI.Blocking.Pipe.Tier.LiteWheels

/-! All row bands share the same physical directory and numeric block layout. -/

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
    {g : Pilot w rq hs} {u : TrackList w rq L hs} {s : Domain I}

def common (s : Domain I) {w : Zone I X K} {q : Room w.plan.slot} :
    {L : Finset I} → {hs : List (Finset I)} → TrackList w q L hs → Prop
  | _,_,.last _ a => a.area = s
  | _,_,.next b r => b.area = s ∧ common s r

theorem common_cast {U : Finset I} (e : L = U)
    (u : TrackList w rq L hs) (h : common s u) : common s (e ▸ u : TrackList w rq U hs) := by
  subst U
  exact h

theorem common_line (a : Layout I rq) (e : w.flag = true) (n : ℕ) (j : n ≤ rq.interval) :
    common a.area (lineUp w a e n j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lineUp]
    exact ⟨rfl, common_cast _ _ (ih (by omega))⟩

theorem common_pilot (a : Layout I rq) (h : w.live = a.area.live) (e : w.flag = true) :
    common (assemble a h e).base.area (assemble a h e).body := by
  simp only [assemble]
  exact common_cast _ _ (common_line a e _ le_rfl)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

