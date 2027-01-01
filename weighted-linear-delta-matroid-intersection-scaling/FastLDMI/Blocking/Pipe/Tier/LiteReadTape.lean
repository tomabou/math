import FastLDMI.Blocking.Pipe.Tier.LiteReadReport

/-! Gather physical report lists into the compact decoder input. The scan charges list closure separately from callbacks. -/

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

def readTape (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K) (D : Type) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    (trackWires w A D v).Reports → Result (Record I X K)
  | _,_,.last _ _,x =>
    let r := replies (X:=X) w.plan.row w.sources x.1
    ⟨([],r.value),r.cost⟩
  | _,_,.next _ v,x =>
    let z : Slip I X K := (x.1,x.2.2.2.2.1)
    let r := readTape w A D v x.2.2.2.2.2.2.2
    ⟨(z::r.value.1,r.value.2),r.cost⟩

def readReports (A : I → I → K) (g : Pilot w rq hs) (D : Type) (x : (wheels A g D).Reports) :
    Result (Compact I X K) :=
  let z := readTape w A D g.body x.2.2
  ⟨⟨x.2.1,z.value.1,z.value.2⟩,z.cost+closeBuffers hs.length⟩


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

