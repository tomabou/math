import FastLDMI.Blocking.Pipe.Scalar.KitCost

/-! The initialized scalar period algorithm. Equality to the canonical arrays is a representation invariant, proved by compile_value. -/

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

def engage (kit : MM.Result (Kit I K cap)) (z : MM.Result (Decision I D × Resolution D I K)) :=
  MM.Result.mk z.value (callWith 8 + kit.cost + fields 8 + callWith 8 + z.cost + produce 1)

def Engine (o : Arms.Dag.Order I) (h : DenseRow o) (A : I → I → K)
    (S L : Finset I) (φ : I → I) (width depth cap batch limit : ℕ)
    (mode : Bool) (bids : List (Bid D I K))
    (z : MM.Result (Decision I D × Resolution D I K)) :=
  let kit := compile o h A S L φ width depth cap mode
  kit.value = canonical o A S L φ width depth cap mode ∧
  ∃ q, Procedure (zone o A S L φ cap mode) kit.value.names kit.value.masks cap
    batch limit bids q ∧ z = engage kit q

theorem Engine.unique {h : DenseRow o} {u v : MM.Result (Decision I D × Resolution D I K)}
    (a : Engine o h A S L φ width depth cap batch limit mode bids u)
    (b : Engine o h A S L φ width depth cap batch limit mode bids v) : u = v := by
  obtain ⟨_,q,x,rfl⟩ := a
  obtain ⟨_,r,y,rfl⟩ := b
  rw [x.unique y]

def engineWork (names cap num depth limit batch : ℕ) (gas : Spool.Bill I) :=
  let W := memoryWidth names cap
  (depth+1)*(800*W) + procedureWork W names num depth limit batch gas + 60

structure Produced (names cap num depth batch limit : ℕ) (bill : Spool.Bill I)
    {link : Memo.Link X I K} (out : Ending D link)
    (z : MM.Result (Decision I D × Resolution D I K)) : Prop where
  answer : z.value.2 = reportEnding out
  fetched : bill.columns ⊆ z.value.1.cache
  runs : z.value.1.record.length ≤ searches num
  volume : ∀ l ∈ z.value.1.record, Regulated batch limit (7*depth+3)
    (totalGas batch limit (7*depth+3) bill) l
  time : z.cost ≤ engineWork names cap num depth limit batch bill

theorem engine_spec (h : DenseRow o) (g : Guide A S L) (v : Palette A S L φ)
    (w : Fintype.card I ≤ width * depth)
    (n : 2 * Fintype.card I + 2 * bids.length + depth ≤ cap) (e : 0 < limit)
    (batch : ℕ) (mode : Bool) :
    ∃ z, Engine o h A S L φ width depth cap batch limit mode bids z ∧
    ∃ (out : Ending D (Bank.program o A S L φ width depth cap)), ∃ loads bill,
      Bank.Period o A S L φ width depth cap bids out ∧
      Timed mode (Bank.machine o φ cap) A S L (Bank.list _ cap) (Bank.ports _ cap)
        cap (Bank.rows (L \ S) width depth) (Bank.stampAt _ cap) bids out loads bill ∧
      Produced Nrows cap bids.length depth batch limit bill out z := by
  obtain ⟨out,y,_⟩ := Bank.period g v w n o
  have r := Bank.program_valid (o:=o) (cap:=cap) g v w
  have l : 2*Nrows+2*bids.length+(Bank.rows (L \ S) width depth).length ≤ cap := by
    rw [Bank.rows_length];exact n
  have st := Bank.stamps (n:=Nrows) (cap:=cap) (n₀:=bids.length) (by omega)
  obtain ⟨ld,b,t⟩ := timed r g v Bank.sockets st l y mode
  obtain ⟨q,a,p⟩ := procedure_spec (zone o A S L φ cap mode) r v Bank.sockets st e batch l y t
  let kit := compile o h A S L φ width depth cap mode
  have m : kit.value = canonical o A S L φ width depth cap mode := compile_value h
  rw [Bank.rows_length,zone_size,Axis.length_eq] at p
  refine ⟨engage kit q,⟨m,q,?_,rfl⟩,out,ld,b,y,t,p.answer,p.fetched,p.runs,p.volume,?_⟩
  · dsimp only
    rw [compile_value h];exact a
  have u : kit.cost ≤ (depth+1)*(800*memoryWidth Nrows cap) := compile_cost h
  have := p.time
  simp only [engineWork,engage]
  scalar_charges

end Setup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
