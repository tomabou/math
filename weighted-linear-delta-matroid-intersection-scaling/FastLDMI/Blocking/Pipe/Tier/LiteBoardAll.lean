import FastLDMI.Blocking.Pipe.Tier.LiteBoardControl

/-! A complete chain of zero-filled templates. Clearing the matrix field at each stage commutes with compilation, including all initial states and the report reader. -/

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

def scrub (w : Zone I X K) {q : Room w.plan.slot} :
    {L : Finset I} → {hs : List (Finset I)} →
    TrackList w q L hs → TrackList (use w 0) q L hs
  | _,_,.last L a => .last L a
  | _,_,.next b v => .next (readAt b 0) (scrub w v)

def scrubPilot (g : Pilot w rq hs) : Pilot (use w 0) rq hs :=
  ⟨g.base,g.live,scrub w g.body⟩

theorem scrub_tracks (A : I → I → K) (μ : List X) (D : Type) (u : TrackList w rq L hs) :
    trackBoard (use w 0) A μ D (scrub w u) = trackBoard w A μ D u := by
  induction u with
  | last => rfl
  | next b v ih =>
    rw [scrub,track_step,track_step,ih]
    exact join_blind b A μ _

def fullBoard (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) :
    Board I K D (Bid D I K) (Compact I X K) :=
  Board.ofRig (wheels A g D) (warmup A μ g D) (readReports A g D)

def fullFrame (g : Pilot w rq hs) (v : SectionBoard I X K D) :
    Board I K D (Bid D I K) (Compact I X K) :=
  let x := Rig.layer (opening w.matrix (startBids g.base w g.live D)).plain .ordinary v.hardware
  let z := Rig.layer (direct (bidsMeter D g.base w.plan.row) (silent ..)).plain .pair x
  ⟨z,⟨(none,(0,none),v.initial.value),callWith 3+v.initial.cost+localOps 6 1 10⟩,
    fun x =>
      let r := v.decode x.2.2
      ⟨⟨x.2.1,r.value.1,r.value.2⟩,r.cost+closeBuffers hs.length⟩⟩

theorem scrub_full (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) :
    fullBoard A μ (scrubPilot g) D = fullBoard A μ g D :=
  congrArg (fullFrame g) (scrub_tracks A μ D g.body)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

