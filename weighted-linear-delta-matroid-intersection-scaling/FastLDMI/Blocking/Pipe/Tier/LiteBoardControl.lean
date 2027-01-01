import FastLDMI.Blocking.Pipe.Tier.LiteBoardBlind

/-! Abstract the two stateful poll routines whose implementation uses case analysis, to compare the full dependent initial and decoding functions without casts. -/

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

def joinControl (b : Stage w rq) (A : I → I → K) (μ : List X)
    (v : SectionBoard I X K D)
    (post : Inbox I K → Option (Dispatch X I K) →
      Result (Output I (Dispatch X I K) (Option (Dispatch X I K)) × List Unit))
    (desk : Inbox I K → Station rq I K →
      Result (Output I (Dispatch X I K) (Station rq I K) × List (Stroke I X K))) : SectionBoard I X K D :=
  let a := Rig.layer (postTwo b).plain .ordinary v.hardware
  let l := Rig.layer (Chip.mk (α:=Cable.bare I (Dispatch X I K))
      (β:=Cable.bare I (Dispatch X I K)) (Option (Dispatch X I K)) Unit
      (fun _ => 0) post (postOne w).take) .ordinary a
  let r := Rig.layer (Chip.mk (α:=Cable.bare I (Shipment I X K))
      (β:=Cable.bare I (Dispatch X I K)) (Station rq I K) (Stroke I X K)
      Station.balance desk (deskChip b A).take) .ordinary l
  let j := Rig.layer (frontTwo w).plain .ordinary r
  let i := Rig.layer (frontOne w).plain .ordinary j
  let t := Rig.layer (front w rq A).plain .ordinary i
  let z := Rig.layer (listen b.toLayout w.matrix (reader b) (flags ..)).plain .ordinary t
  let m := use w 0
  let o := enumerate w.plan.row w.H
  let d := start m rq μ
  let f := Sensor.start rq w.H w.plan.base K
  ⟨z,⟨(none,f.value,none,none,d.value,none,none,v.initial.value),
    installCost m rq μ + callWith 2 + o.cost + callWith 4 + v.initial.cost + localOps 8 1 20⟩,
    fun x =>
      let l : Slip I X K := (x.1,x.2.2.2.2.1)
      let u := v.decode x.2.2.2.2.2.2.2
      ⟨(l::u.value.1,u.value.2),u.cost⟩⟩

theorem join_blind (b : Stage w rq) (A : I → I → K) (μ : List X)
    (v : SectionBoard I X K D) :
    joinStage (readAt b 0) A μ v = joinStage b A μ v := by
  have p : (postOne (use w 0)).poll = (postOne w).poll := by
    funext m x
    cases x <;> rfl
  have d : residentOut (readAt b 0) A = residentOut b A := by
    funext m x
    have j : residentSent (readAt b 0) A m x = residentSent b A m x := rfl
    simp only [residentOut,j]
    cases residentSent b A m x <;> rfl
  exact congrArg₂ (joinControl b A μ v) p d


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

