import FastLDMI.Blocking.Pipe.Tier.LiteTrialHeard

/-! Actual bisection, retaining the final cache. The trial transcript reports the final ledger first, with numeric responses in the corresponding order. -/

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

variable {Y : Type}

def noRounds (Y : Type) : Result (List Y) := ⟨[],test1+produce 1⟩

def addRound (a : Result Y) (b : Result (List Y)) :=
  MM.Result.mk (a.value::b.value)
    (readNode 2+callWith 1+a.cost+callWith 2+b.cost+push1+produce 1)

def bisection (r : Probe I K D Y) : ℕ → ℕ → ℕ →
    Result (Interrogation I D) × Result (List Y)
  | 0,lo,_ => (⟨⟨lo,[]⟩,test1+pass1+returnArgs 3⟩, noRounds Y)
  | n+1,lo,hi =>
    if lo < hi then
      let x := r (midpoint lo hi)
      let ij := Conveyor.choose lo hi x.1.value.answer
      let v := bisection r n ij.1 ij.2
      (⟨⟨v.1.value.position,x.1.value.ledger::v.1.value.record⟩,searchStep+x.1.cost+v.1.cost⟩,
       addRound x.2 v.2)
    else (⟨⟨lo,[]⟩,searchDone⟩,noRounds Y)

def decision (r : Probe I K D Y) (xs : List (Bid D I K)) :
    Result (Decision I D × Inbox I K) × Result (List Y) :=
  let n := lengthRun xs
  let a := bisection r (n.value+1) 0 (n.value+1)
  let v := r a.1.value.position
  (⟨(⟨a.1.value.position,v.1.value.answer,v.1.value.cache,v.1.value.ledger::a.1.value.record⟩,
    v.1.value.inbox),searchSetup+n.cost+a.1.cost+v.1.cost⟩,addRound v.2 a.2)

def choosePrefix (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (p : Backend I K D)
    (storage limit : ℕ) (xs : List (Bid D I K)) :=
  let n := lengthRun hs
  let fuel := Flow.reserve storage n.value rq.interval limit
  let z := decision (probe A μ g p limit fuel xs) xs
  (MM.Result.mk z.1.value (indexBudgetTime+n.cost+z.1.cost+4*arith1),z.2)


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

