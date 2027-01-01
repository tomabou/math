import FastLDMI.Blocking.Pipe.Tier.CircuitDescent

/-! # Paying for the set reduction and the recursive result before using them -/

namespace FastLDMI
open LDMI Matrix
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset Micro Arms.Dag
open MM (Result)
open Control
noncomputable section
namespace Pairing

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
set_option maxHeartbeats 290000

variable {I X K D : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
  [Fintype I] [Fintype X]

open Blocking.Route.Pipe (Reply)

def pull (w : Zone I X K) (q : Room w.plan.slot) (bot : List (Reply I K)) :
    Finset I → List (Finset I) → List (Slip I X K) → Wire.Shipment I K
  | L,H::hs,z::zs =>
    let m := Wire.reduced w L H
    let r := pull w q bot m.value hs zs
    let a := Wire.Parser.decode z.2 r.value.2
    let t := Wire.layer ((w.atLive L).slab H) q r.value.1 z.1 a.value
    ⟨t.value,2*readNode 2 + fields 2 + callWith 2 + m.cost +
      callWith 6 + r.cost + fields 2 + callWith 2 + a.cost +
      fields 2 + fields 8 + formNode 8 + callWith 5 + t.cost + produce 2⟩
  | _,_,_ => Wire.origin bot

theorem pull_eq (w : Zone I X K) (q : Room w.plan.slot) (bot : List (Reply I K))
    (L : Finset I) (hs : List (Finset I)) (zs : List (Slip I X K)) :
    pull w q bot L hs zs = Wire.descend w q bot L hs zs := by
  induction hs generalizing L zs with
  | nil => cases zs <;> rfl
  | cons h hs ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      simp only [pull,Wire.descend,ih,Wire.up]
      congr 1
      ac_rfl

end Pairing
end
end FastLDMI
