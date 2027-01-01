import FastLDMI.Blocking.Pipe.Scalar.LagEngine

/-! The numerical diagonal price is part of the same execution as the returned answer. -/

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

theorem routed_spec (h : DenseRow o) (g : Guide A S L) (v : Palette A S L φ)
    (w : Fintype.card I ≤ width * depth)
    (n : 2 * Fintype.card I + 2 * bids.length + depth ≤ cap) (e : 0 < limit)
    (batch : ℕ) (mode : Bool) (back : Backend A) :
    ∃ z, Routed o h A S L φ width depth cap batch limit mode back bids z ∧
    ∃ (out : Ending D (Bank.program o A S L φ width depth cap)), ∃ loads bill,
      Bank.Period o A S L φ width depth cap bids out ∧
      Timed mode (Bank.machine o φ cap) A S L (Bank.list _ cap) (Bank.ports _ cap)
        cap (Bank.rows (L \ S) width depth) (Bank.stampAt _ cap) bids out loads bill ∧
      RoutedBill Nrows cap bids.length depth batch limit back.work bill out z := by
  obtain ⟨out,y,_⟩ := Bank.period g v w n o
  have r := Bank.program_valid (o:=o) (cap:=cap) g v w
  have l : 2*Nrows+2*bids.length+(Bank.rows (L \ S) width depth).length ≤ cap := by
    rw [Bank.rows_length];exact n
  have st := Bank.stamps (n:=Nrows) (cap:=cap) (n₀:=bids.length) (by omega)
  obtain ⟨ld,b,t⟩ := timed r g v Bank.sockets st l y mode
  obtain ⟨q,a,p⟩ := procedure_spec (lagZone o A S L φ cap mode back) r v Bank.sockets st e batch l y t
  let kit := compile o h A S L φ width depth cap mode
  have m : kit.value = canonical o A S L φ width depth cap mode := compile_value h
  rw [Bank.rows_length,lagSize,Axis.length_eq] at p
  refine ⟨engage kit q,⟨m,?_,q,?_,rfl⟩,out,ld,b,y,t,p.answer,p.fetched,p.runs,p.volume,?_⟩
  · dsimp only
    rw [compile_value h,lagSeeds];rfl
  · dsimp only
    rw [compile_value h];exact a
  have u : kit.cost ≤ (depth+1)*(800*memoryWidth Nrows cap) := compile_cost h
  have := p.time
  simp only [routedWork,engage]
  scalar_charges

end Setup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
