import FastLDMI.Blocking.Pipe.Tier.PrimePay

/-! Feed both incoming and outgoing lookups from one cursor. The stage charge is the reset charge, covering the directory, sensor and control setup. -/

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
def connect (b : Stage w rq) (A : I → I → K) (v : SectionBoard I X K D)
    (listen : Hearing I X K) (payL payR : Send I K (Shipment I X K))
    (billL : Send I K (Dispatch X I K)) (billR : Mail X I K → Option I) (d : Station rq I K) (prepare : ℕ) :
    SectionBoard I X K D :=
  let a := Rig.layer (lastRelease b billR) .ordinary v.hardware
  let l := Rig.layer (wire billL) .ordinary a
  let r := Rig.layer (deskChip b A).plain .ordinary l
  let j := Rig.layer (wire payR) .ordinary r
  let i := Rig.layer (wire payL) .ordinary j
  let t := Rig.layer (Hardware.front w rq A).plain .ordinary i
  let z := Rig.layer (listening b listen) .ordinary t
  let o := enumerate w.plan.row w.H
  let f := Sensor.start rq w.H w.plan.base K
  ⟨z,⟨(none,f.value,none,none,d,none,none,v.initial.value),
    prepare + callWith 2 + o.cost + callWith 4 + v.initial.cost + localOps 8 1 20⟩,
    fun x =>
      let l : Slip I X K := (x.1,x.2.2.2.2.1)
      let u := v.decode x.2.2.2.2.2.2.2
      ⟨(l::u.value.1,u.value.2),u.cost⟩⟩

def attach (b : Stage w rq) (A : I → I → K) (e : Seed I X K)
    (v : SectionBoard I X K D) : SectionBoard I X K D :=
  let m := use w 0
  connect b A v (address b e) (payLeft e) (payRight e) (payFirst e) (second e)
    (load m rq e).value (install m rq e)

theorem Installed.attach_eq (j : Installed (use w 0) rq μ c) (b : Stage w rq)
    (A : I → I → K) (v : SectionBoard I X K D) :
    attach b A c v = joinStage b A μ v := by
  rw [attach,j.address_eq b,j.left_eq,j.right_eq,j.first_eq,j.backward,j.loaded,j.billed]
  rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

