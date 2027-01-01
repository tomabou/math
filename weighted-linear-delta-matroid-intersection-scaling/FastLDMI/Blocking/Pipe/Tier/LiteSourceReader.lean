import FastLDMI.Blocking.Pipe.Tier.LiteMailReader

/-! Source probes also return the two selected coordinates. On replay this answer is emitted with the charged send. -/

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

def sourcePair (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) (i : I) :
    Result (Reply I K) :=
  let t := localBlend S x y i
  let p := lastPair o S t.value t.value
  let r := match p.value with
    | none => Reply.loss ∅
    | some j => Reply.win (.base i j)
  ⟨r,2*callWith 4+t.cost+p.cost+localOps 6 3 8⟩

theorem sourcePair_value (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) (i : I) :
    (sourcePair o S x y i).value = leaders o S x y i := by
  simp only [sourcePair,lastPair_ok,localBlend,leaders]
  cases o.last S (Route.offer (later x y i)) (Route.offer (later x y i)) <;> rfl

theorem sourcePair_cost (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) (i : I) :
    (sourcePair o S x y i).cost ≤ 230*(S.card+1) := by
  have := localBlend_cost S x y i
  have := lastPair_cost o S (localBlend S x y i).value (localBlend S x y i).value
  simp only [sourcePair,localOps];scalar_charges

def sourceReply (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) :
    Result (Reply I K) :=
  let v := lastPair o S x y
  match v.value with
  | none => ⟨.loss ∅,callWith 4+v.cost+localOps 3 2 2⟩
  | some i =>
    let r := if x i = 0 then sourcePair o S y x i else sourcePair o S x y i
    ⟨r.value,callWith 4+v.cost+directRow+callWith 5+r.cost+localOps 8 3 3⟩

theorem sourceReply_value (o : Arms.Dag.Order I) (S : Finset I) (x y : I → K) :
    (sourceReply o S x y).value = source o S x y := by
  simp only [sourceReply,lastPair_ok,source]
  cases o.last S (Route.offer x) (Route.offer y) with
  | none => rfl
  | some i =>
    by_cases m : x i = 0 <;> simp only [m,if_true,if_false,sourcePair_value]

theorem sourceReply_cost (a : Layout I q) (o : Arms.Dag.Order I) (S : Finset I)
    (x y : I → K) :
    (sourceReply o S x y).cost ≤ 440*(q.interval*q.term) := by
  have t : S.card+1 ≤ q.interval*q.term := by
    have r := a.padded o
    rw [Axis.length_eq] at r
    exact (Nat.add_le_add_right (card_le_univ _) _).trans r
  have k := lastPair_cost o S x y
  simp only [sourceReply,localOps,directRow]
  split
  · scalar_charges
  next i _ =>
    have := sourcePair_cost o S y x i
    have := sourcePair_cost o S x y i
    split <;> scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

