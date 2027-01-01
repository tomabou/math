import FastLDMI.Blocking.Pipe.Tier.HandleBootMap

/-! Row-parameterized direct circuit reconstruction. The parser and the evaluator are the original polymorphic functions, with arbitrary handle payload in place of coefficients. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

variable [Fintype I] [Fintype X] [Field K] [DecidableEq K]
open Boot
namespace Tagged

def layer (r₀ : Rows I U) (w : Zone I X K) (q : Room w.plan.slot) (α : Panel I)
    (bs : List Bool) (ts : List (Turn I X U)) : Result (Panel I × List (Ack I U)) :=
  let s := boot r₀ w q α
  let y := batch r₀.matrix w.live w.plan.ord ts s.value
  let r := refill bs y.value.2
  ⟨(y.value.1,r.value),callWith 3 + s.cost + fields 4 + callWith 5 +
    y.cost + fields 2 + callWith 2 + r.cost + produce 2⟩

def up (r₀ : Rows I U) (w : Zone I X K) (q : Room w.plan.slot) (L H : Finset I) (r : Shipment I U)
    (ds : List Bool) (ts : List (Turn I X U)) : Shipment I U :=
  let t := layer r₀ ((w.atLive L).slab H) q r.value.1 ds ts
  ⟨t.value,2*readNode 2 + fields 2 + callWith 2 + (reduced w L H).cost +
    callWith 6 + r.cost + fields 2 + fields 8 + formNode 8 + callWith 5 + t.cost + produce 2⟩

def descend (r₀ : Rows I U) (w : Zone I X K) (q : Room w.plan.slot) (bot : List (Reply I U)) :
    Finset I → List (Finset I) → List (Slip I X U) → Shipment I U
  | L,H::hs,z::zs =>
    let r := descend r₀ w q bot (reduced w L H).value hs zs
    let a := Parser.decode z.2 r.value.2
    let b := up r₀ w q L H r z.1 a.value
    ⟨b.value,fields 2 + callWith 2 + a.cost + b.cost⟩
  | _,_,_ => origin bot

def direct (r₀ : Rows I U) (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I U)) (strip : Compact I X U) : Result (Lite.Chart D I U) :=
  compile strip.flags bs (descend r₀ w q strip.bottom w.live hs strip.layers)

end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

