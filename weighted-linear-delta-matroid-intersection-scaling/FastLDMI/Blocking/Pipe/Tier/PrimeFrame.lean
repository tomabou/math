import FastLDMI.Blocking.Pipe.Tier.PrimeLine

/-! Enter the synchronized cursor at the first record. The outer two layers close the report using the known number of slabs. -/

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
namespace Supplied

open Station Hardware
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

variable {c : Seed I X K} {ss : List (Seed I X K)}
set_option synthInstance.maxSize 2200
abbrev BidBoard (I X K D : Type) [LinearOrder I] [Field K] :=
  Board I K D (Bid D I K) (Compact I X K)

def surround (w : Zone I X K) {q : Room w.plan.slot} (a : Layout I q)
    (h : w.live = a.area.live) (depth : ℕ) (v : SectionBoard I X K D) :
    BidBoard I X K D :=
  let x := Rig.layer (Hardware.opening w.matrix (startBids a w h D)).plain .ordinary v.hardware
  let z := Rig.layer (Hardware.direct (bidsMeter D a w.plan.row) (silent ..)).plain .pair x
  ⟨z,⟨(none,(0,none),v.initial.value),callWith 3+v.initial.cost+localOps 6 1 10⟩,
    fun x =>
      let r := v.decode x.2.2
      ⟨⟨x.2.1,r.value.1,r.value.2⟩,r.cost+closeBuffers depth⟩⟩

theorem assembly_cursor (A : I → I → K) (μ : List X) (D : Type) (a : Layout I rq)
    (h : w.live = a.area.live) (e : w.flag = true) :
    let ms := Bank.rows a.area.ordinary a.area.width rq.interval
    Cursor w a A D rq.interval w.live ms (expectedLine (use w 0) μ w.live ms)
      (trackBoard w A μ D (assemble a h e).body) := by
  have j : a.area.remaining rq.interval = w.live := by
    rw [←a.levels,Domain.before a.valid,h]
  simp only [assemble,section_cast]
  rw [← j]
  exact cursor_line A μ D a e rq.interval le_rfl

theorem full_eq (A : I → I → K) (μ : List X) (D : Type) (g : Pilot w rq hs) :
    surround w g.base g.live hs.length (trackBoard w A μ D g.body) =
      fullBoard A μ g D := rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

