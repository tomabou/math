import FastLDMI.Blocking.Pipe.Scalar.Fuel

/-! Top-level compiled forward search. The separation proof is used solely as a specification. The procedure itself consumes just the public slab plan, the queue of root requests and the prescribed integer thresholds. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {script : Script X K D W w₀.stack}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

variable {bids : List (Bid D I K)} {out : Ending D link} {loads : List Census}
    {m₀ : Bool} {port : Ports X} {stamp : ℕ → X}

open Control

def indexBudgetTime :=
  sendArgs 1 + (arith1+arith1+arith1+arith1+arith1) +
    (arith1+arith1+arith1+arith1+arith1+arith1+arith1+arith1) + sendArgs 6 + returnArgs 1

def select (w : Zone I X K) (μ : List X) (hs : List (Finset I))
    (storage k limit : ℕ) (bids : List (Bid D I K)) : MM.Result (Decision I D) :=
  let n := lengthRun hs
  let fuel := publicBudget storage n.value k limit
  let z := decidePrefix w.dia (w₀:=conveyor w μ hs D) (stackCode w μ hs D) k limit fuel bids
  ⟨z.value,indexBudgetTime+n.cost+z.cost⟩

def forwardWork (W names num depth limit gas : ℕ) :=
  indexBudgetTime + 8*depth + 3 + decisionBound W names num limit (7*depth+3) gas

def expected (bids : List (Bid D I K)) (out : Ending D link) :=
  if out.winner.isSome then out.size else bids.length+1

structure Found (k limit depth W names : ℕ) (bids : List (Bid D I K))
    (out : Ending D link) (bill : Spool.Bill I) (r : MM.Result (Decision I D)) : Prop where
  position : r.value.position = expected bids out
  answer : r.value.answer = out.winner.isSome
  fetched : bill.columns ⊆ r.value.cache
  runs : r.value.record.length ≤ searches bids.length
  volume : ∀ l ∈ r.value.record, Regulated k limit (7*depth+3)
    (totalGas k limit (7*depth+3) bill) l
  time : r.cost ≤ forwardWork W names bids.length depth limit (totalGas k limit (7*depth+3) bill)

theorem select_spec (w : Zone I X K)
    (t : Timed w.flag w.plan w.matrix w.sources w.live μ w.ports cap hs w.stamp
      bids out loads bill)
    (s : Scan w.plan.row w.sources w.live w.stamp link link.first w.plan.base bids out)
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs link)
    (v : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (k : ℕ) (e : 0 < limit) :
    Found k limit hs.length w.size w.dia.len bids out bill
      (select w μ hs cap k limit bids) := by
  have h := fuel_bound t s v k limit
  have p := conveyor_ok (D:=D) w g t.executed (us:=taken out) (by simp)
  have a := decidePrefix_spec w.dia (stackCode w μ hs D) p t.passes e
    (budget:=publicBudget cap hs.length k limit) (by rw [conveyor_depth];exact h)
  rw [conveyor_depth] at a
  obtain ⟨x,y,z,r,m,c⟩ := a
  simp only [select,length_value]
  refine ⟨?_,y,z,r,m,?_⟩
  · simpa only [cutoff,taken_length] using x
  dsimp only [forwardWork]
  have := length_time hs
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
