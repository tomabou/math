import FastLDMI.Blocking.Pipe.Tier.LiteInterleave

/-! Account for startup and issued columns separately in each trial. The final trial heads the retained record and leaves the cache for replay. -/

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

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}

open Numeric

def startTrial (μ : List X) (g : Pilot w rq hs) (l : Ledger I D) :
    Result (Inbox I K) :=
  let z := boot μ g D
  let clear := w.dia.len*(test1+fetch1+store1+pass1)
  let v := receiveLedger g.base w.plan.row w.matrix l (fun _ => none)
  ⟨v.value,clear + callWith 2 + z.cost + callWith 5 + v.cost + localOps 12 2 9⟩

def previous (μ : List X) (g : Pilot w rq hs) : List (Ledger I D) → ℕ
  | [] => test1
  | l::ls =>
    readNode 2+callWith 3+(startTrial μ g l).cost+callWith 3+previous μ g ls+pass1

def account (μ : List X) (g : Pilot w rq hs) : List (Ledger I D) → Result (Inbox I K)
  | [] => ⟨fun _ => none,test1+produce 1⟩
  | l::ls =>
    let v := startTrial μ g l
    ⟨v.value,readNode 2+callWith 3+previous μ g ls+callWith 3+v.cost+produce 1⟩

theorem paid_cache (μ : List X) (g : Pilot w rq hs) {r : Decision I D}
    (e : FreshFinal r) :
    holds g.base w.matrix (account μ g r.record).value r.cache := by
  obtain ⟨l,ls,t,j⟩ := e
  rw [t]
  exact ledger_holds g.base w.plan.row j (by simp [holds])

theorem one_trial (μ : List X) (g : Pilot w rq hs) (l : Ledger I D) :
    (startTrial μ g l).cost ≤
      (hs.length+1)*(1800*cells w) + 64*l.count + l.size*oneFile rq := by
  have y := boot_time μ g D
  have d := ledger_time g.base w.plan.row w.matrix l (fun _ => none)
  have r : (hs.length+1)*(1600*cells w) + 200*cells w ≤ (hs.length+1)*(1800*cells w) := by
    have n := Nat.mul_le_mul_left hs.length (show 1600*cells w ≤ 1800*cells w by omega)
    simp only [Nat.add_mul,one_mul];omega
  have v : w.dia.len + 1 ≤ cells w := by unfold cells;omega
  simp only [startTrial,localOps]
  scalar_charges

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

