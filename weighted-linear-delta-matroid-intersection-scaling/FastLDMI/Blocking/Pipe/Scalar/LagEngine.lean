import FastLDMI.Blocking.Pipe.Scalar.LagTile

/-! Specialize the same measured period to a delayed numerical diagonal. -/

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

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

variable {mode : Bool} {batch limit : ℕ} {bids : List (Bid D I K)}
namespace Setup
local notation "Nrows" => Fintype.card I

variable {height : ℕ} {r : LocalData I K}

def lagZone (o : Arms.Dag.Order I) (A : I → I → K) (S L : Finset I) (φ : I → I)
    (cap : ℕ) (mode : Bool) (b : Backend A) :=
  {zone o A S L φ cap mode with backend := b}

theorem lagSize (b : Backend A) :
    (lagZone o A S L φ cap mode b).size = memoryWidth Nrows cap + b.work := by
  unfold Zone.size
  change (zone o A S L φ cap mode).dia.len + (zone o A S L φ cap mode).dex.len +
    b.work + 1 = _
  rw [Axis.length_eq,Axis.length_eq,Fintype.card_fin,memory]
  omega

theorem lagSeeds (b : Backend A) (μ : List (Bank.Label Nrows cap))
    (U : Finset I) (hs : List (Finset I)) :
    expectedLine (lagZone o A S L φ cap mode b) μ U hs =
    expectedLine (zone o A S L φ cap mode) μ U hs := by
  induction hs generalizing U with
  | nil => rfl
  | cons H hs ih => rw [expectedLine,expectedLine,ih];rfl

def Routed (o : Arms.Dag.Order I) (h : DenseRow o) (A : I → I → K)
    (S L : Finset I) (φ : I → I) (width depth cap batch limit : ℕ)
    (mode : Bool) (b : Backend A) (bids : List (Bid D I K))
    (z : MM.Result (Decision I D × Resolution D I K)) :=
  let kit := compile o h A S L φ width depth cap mode
  let u := lagZone o A S L φ cap mode b
  kit.value = canonical o A S L φ width depth cap mode ∧
  kit.value.seeds = expectedLine u kit.value.names L kit.value.masks ∧
  ∃ q, Procedure u kit.value.names kit.value.masks cap
    batch limit bids q ∧ z = engage kit q

theorem Routed.unique {h : DenseRow o} {u v : MM.Result (Decision I D × Resolution D I K)}
    {b : Backend A}
    (x : Routed o h A S L φ width depth cap batch limit mode b bids u)
    (y : Routed o h A S L φ width depth cap batch limit mode b bids v) : u = v := by
  obtain ⟨_,_,q,x,rfl⟩ := x
  obtain ⟨_,_,r,y,rfl⟩ := y
  rw [x.unique y]

def routedWork (names cap num depth limit batch extra : ℕ) (gas : Spool.Bill I) :=
  let W := memoryWidth names cap
  (depth+1)*(800*W) + procedureWork (W+extra) names num depth limit batch gas + 60

structure RoutedBill (names cap num depth batch limit extra : ℕ) (bill : Spool.Bill I)
    {link : Memo.Link X I K} (out : Ending D link)
    (z : MM.Result (Decision I D × Resolution D I K)) : Prop where
  answer : z.value.2 = reportEnding out
  fetched : bill.columns ⊆ z.value.1.cache
  runs : z.value.1.record.length ≤ searches num
  volume : ∀ l ∈ z.value.1.record, Regulated batch limit (7*depth+3)
    (totalGas batch limit (7*depth+3) bill) l
  time : z.cost ≤ routedWork names cap num depth limit batch extra bill

end Setup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
