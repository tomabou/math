import FastLDMI.Blocking.Pipe.Tier.LiteForwarder

/-! The first stage forwards opaque bid tokens and publishes the pair request. Subsequent stages see delivered immutable row handles. Stamp and serial accesses clip large speculative indices. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

def offerCode (I K D : Type) [LinearOrder I] [Fintype I] (q : Room d) :
    Flow.Controller q.interval q.term (terminalStream I K D) :=
  routine _ (fun s => match s with
    | none => ⟨none,localOps 1 1 1⟩
    | some x => ⟨some (⟨some x,none,true⟩,none),localOps 4 1 10⟩)
    receive (by intro s;cases s <;> rfl)
    (by rintro (_|s) f h;cases h;exact fun _ => rfl;contradiction)
    (by
      have := q.one
      intro s;cases s <;> simp only [localOps] <;> scalar_charges)
    (receive_time q)

def offerTest (a : Layout I q) (w : Zone I X K) :
    Marked D I K → Result (Output I (Mail X I K) (Marked D I K))
  | (_,none) => ⟨none,localOps 3 1 1⟩
  | (n,some j) =>
    let g := (Row.ofRow a.area j.y).bits.test a.area.levels
    let v := if g.value = false then (pause,(n,none))
      else
        let m := Mail.mk n none (w.stamp (min n w.dex.len)) j.x j.y
        (Pulse.mk (some m) none false,(n+1,none))
    ⟨some v,callWith 2+g.cost+localOps 12 4 18+2*arith1⟩

theorem offer_value (a : Layout I q) (w : Zone I X K) (e : w.live = a.area.live)
    (s : Marked D I K) :
    (offerTest a w s).value = report (openPair w.plan.row w.live w.stamp) s := by
  rcases s with ⟨n,_|j⟩
  · rfl
  have v : ((Row.ofRow a.area j.y).bits.test a.area.levels).value = false ↔
      spot w.plan.row w.live j.y = none := by
    rw [e,←Domain.before a.valid];exact Row.diagnose a.valid ..
  simp only [offerTest,v,w.clipped_stamp,openPair,report]
  split <;> rfl

theorem offer_cost (a : Layout I q) (w : Zone I X K) (s : Marked D I K) :
    (offerTest a w s).cost ≤ 60000*q.term := by
  have := a.dimensions
  rcases s with ⟨n,_|j⟩ <;> simp only [offerTest,localOps,Report.test] <;> scalar_charges

def startBids (a : Layout I q) (w : Zone I X K) (e : w.live = a.area.live)
    (D : Type) : Flow.Controller q.interval q.term
      (openPair (D₀:=D) (K:=K) w.plan.row w.live w.stamp) :=
  routine _ (offerTest a w)
    (fun y x => ⟨(y.1,some x),localOps 2 0 4⟩)
    (offer_value a w e)
    (by
      rintro ⟨n,_|j⟩ f h
      · cases h;exact fun _ => rfl
      rw [openPair] at h;split at h <;> contradiction)
    (offer_cost a w)
    (by have := q.one;intro s x;simp only [localOps];scalar_charges)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

