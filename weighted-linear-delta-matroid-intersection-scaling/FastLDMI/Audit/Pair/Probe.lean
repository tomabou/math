import FastLDMI.Blocking.Pipe.Tier.LiteTrialRun

/-! # The table component of the probe carries the seed cost -/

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

open Flow Hardware Station
open Blocking.Route.Pipe.Memo (Bid)

variable {w : Zone I X K} {q : Room w.plan.slot} {hs : List (Finset I)}

def priceTrial (A : I → I → K) (μ : List X) (g : Pilot w q hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K)) : Probe I K D p.port.Table := fun i =>
  let t := invoke (freshCache K w.dia) ()
  let u := copyBefore i xs
  let y := warmup A μ g D
  let clear := w.dia.len*(test1+fetch1+store1+pass1)
  let f := guard limit (7*hs.length+3) budget
  let initial := p.seed
  let v := Hardware.run p.port q.interval limit f (wheels A g D)
    y.value u.value t.value initial.value (fun _ => none)
  let phase := preparation+t.cost+u.cost+v.1.cost
  let fresh := clear+callWith 2+y.cost+callWith 5+v.2.2.cost+localOps 12 2 9
  (⟨⟨v.1.value.answer,v.1.value.cache,v.1.value.ledger,v.2.2.value⟩,
    phase+fresh⟩,⟨v.2.1.value,callWith 1+initial.cost+callWith 3+v.2.1.cost+produce 1⟩)

theorem trial_eq (A : I → I → K) (μ : List X) (g : Pilot w q hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K)) :
    priceTrial A μ g p limit budget xs = Hardware.probe A μ g p limit budget xs := rfl

theorem seed_in_table (A : I → I → K) (μ : List X) (g : Pilot w q hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K)) (i : ℕ) :
    p.seed.cost ≤ (Hardware.probe A μ g p limit budget xs i).2.cost := by
  rw [← trial_eq]
  exact Nat.le_add_right_of_le (Nat.le_add_right_of_le
    (Nat.le_add_right_of_le (Nat.le_add_left _ _)))

end Pairing
end
end FastLDMI
