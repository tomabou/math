import FastLDMI.Global.Concrete.Preparation
import FastLDMI.TierHandles

/-! One pass over the mask list and its paid seed records. The previous record supplies the live set for the next slab. Missing or extra records give no run. -/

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
def wakeRows (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K) (D : Type) :
    {L : Finset I} → {hs : List (Finset I)} → (g : TrackList w q L hs) →
    Finset I → List (Finset I) → List (Seed I X K) →
    Option (Result (trackWires w A D g).State)
  | _,_,.last _ _,_,[],[] =>
    let d := enumerate w.plan.row w.sources
    some ⟨(none,()),test1 + callWith 2 + d.cost + formNode 4 + produce 2⟩
  | _,_,.next _ g,R,H::ms,e::es =>
    let m := use ((w.atLive R).slab H) 0
    let o := enumerate w.plan.row H
    let a := Sensor.start q H w.plan.base K
    let d := load m q e
    (wakeRows w A D g e.nextLive ms es).map fun t =>
      ⟨(none,a.value,none,none,d.value,none,none,t.value),
        install m q e + callWith 2 + o.cost + callWith 4 + t.cost + localOps 8 1 20⟩
  | _,_,_,_,_,_ => none

theorem wakeRows_eq (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K)
    (μ : List X) (D : Type) (g : TrackList w q L hs) :
    wakeRows w A D g L hs (expectedLine (use w 0) μ L hs) = some (wake w A μ D g) := by
  induction g with
  | last => rfl
  | @next L H hs b v ih =>
    rw [expectedLine,wakeRows]
    have live : (Seed.expected (((use w 0).atLive L).slab H) μ).nextLive = L \ H := rfl
    rw [live,ih]
    rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

