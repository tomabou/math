import FastLDMI.Blocking.Pipe.Tier.LiteLogged

/-! Select only the live-filter bits and the stroke payloads from the operational transcript. -/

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

def portion (b : Stage w rq) (μ : List X) (v : Assembly I (Mail X I K))
    (s : Sheet (launch b μ v).stack) : Slip I X K × Sheet v.stack :=
  ((s.1.1.filterMap present,s.2.2.2.2.1.1.flatMap (mark b)),s.2.2.2.2.2.2.2)

def Short (b : Stage w rq) (μ : List X) (v : Assembly I (Mail X I K))
    (s : Sheet (launch b μ v).stack) :=
  Slip.cost (portion b μ v s).1 + Sheet.weight v.stack (portion b μ v s).2 ≤
    Sheet.weight (launch b μ v).stack s

theorem short_log (b : Stage w rq) (μ : List X) (v : Assembly I (Mail X I K))
    (s : Sheet (launch b μ v).stack)
    (a : (s.2.2.2.2.1.1.flatMap (mark b)).length ≤ s.2.2.2.2.1.1.length) :
    Short b μ v s := by
  have h := List.length_filterMap_le present s.1.1
  change (s.1.1.filterMap present).length + (s.2.2.2.2.1.1.flatMap (mark b)).length +
    Sheet.weight v.stack s.2.2.2.2.2.2.2 ≤
    s.1.1.length + (s.2.1.1.length + (s.2.2.1.1.length + (s.2.2.2.1.1.length +
    (s.2.2.2.2.1.1.length + (s.2.2.2.2.2.1.1.length +
    (s.2.2.2.2.2.2.1.1.length + Sheet.weight v.stack s.2.2.2.2.2.2.2))))))
  omega

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

