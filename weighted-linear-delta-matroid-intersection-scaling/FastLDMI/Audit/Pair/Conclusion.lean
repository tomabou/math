import FastLDMI.Audit.Pair.Descent

/-! # Passing just the returned panel and acknowledgments to the final decoder -/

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

open Blocking.Route.Pipe.Memo (Bid)

def consume (ds : List Bool) (bs : List (Bid D I K))
    (ρ : Wire.Panel I × List (Wire.Ack I K)) : MM.Result (Lite.Chart D I K) :=
  let xs := Wire.refill ds ρ.2
  let r := Wire.inspect bs xs.value
  let t := Wire.finish ρ.1 r.value
  ⟨t.value,fields 3 + callWith 2 + xs.cost + callWith 2 + r.cost + callWith 2 +
    t.cost + produce 1⟩

omit [Field K] [DecidableEq K] [Fintype I] in
theorem consume_eq (ds : List Bool) (bs : List (Bid D I K)) (ρ : Wire.Shipment I K) :
    consume ds bs ρ.value = Wire.conclude ds bs ρ := rfl

def finish (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I K)) (s : Compact I X K) : MM.Result (Lite.Chart D I K) :=
  let r := pull w q s.bottom w.live hs s.layers
  let t := consume s.flags bs r.value
  ⟨t.value,fields 5 + callWith 6 + r.cost + callWith 3 + t.cost + produce 1⟩

theorem finish_eq (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I K)) (s : Compact I X K) :
    finish w q hs bs s = Wire.direct w q hs bs s := by
  rw [finish,pull_eq]
  rfl

end Pairing
end
end FastLDMI
