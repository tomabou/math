import FastLDMI.Blocking.Pipe.Tier.LiteTenderNumeric

/-! The actual prefix trial allocates fresh state, copies its prefix, and drives callbacks only on requests reached by the checkpoint scheduler. -/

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
variable {g : Pilot w rq hs} {p p₀ p₁ : Backend I K D}
   {i j n limit budget storage : ℕ} {xs : List (Bid D I K)}

structure Collected (I K D : Type) where
  answer : Bool
  cache : Finset I
  ledger : Ledger I D
  inbox : Inbox I K

abbrev Probe (I K D T : Type) := ℕ → Result (Collected I K D) × Result T

def probe (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (limit budget : ℕ) (xs : List (Bid D I K)) : Probe I K D p.port.Table := fun i =>
  let t := invoke (freshCache K w.dia) ()
  let u := copyBefore i xs
  let q := warmup A μ g D
  let clear := w.dia.len*(test1+fetch1+store1+pass1)
  let f := guard limit (7*hs.length+3) budget
  let v := run p.port rq.interval limit f (wheels A g D) q.value u.value t.value p.seed.value (fun _ => none)
  let phase := preparation+t.cost+u.cost+v.1.cost
  let fresh := clear+callWith 2+q.cost+callWith 5+v.2.2.cost+localOps 12 2 9
  (⟨⟨v.1.value.answer,v.1.value.cache,v.1.value.ledger,v.2.2.value⟩,
    phase+fresh⟩,p.pack v.2.1)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

