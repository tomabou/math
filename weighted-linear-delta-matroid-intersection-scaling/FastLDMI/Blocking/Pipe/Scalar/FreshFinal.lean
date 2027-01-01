import FastLDMI.Blocking.Pipe.Scalar.LedgerExact

/-! The final replay inherits its cache witness from the very last trial. No additional materialization requests are needed. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace Numeric
variable {D : Type} {W : ℕ} {w : Zone I X K}
    {p : Driver I P Q R} {a b cap limit batch width depth : ℕ}

def FreshFinal (z : Decision I D) :=
  ∃ l ls, z.record = l::ls ∧ Ledger.Fresh ∅ l z.cache

theorem last_trial (axis : Axis I) {w₀ : Assembly I P}
    (script : Script X K D W w₀.stack) (b limit budget : ℕ) (xs : List P) :
    FreshFinal (decidePrefix axis script b limit budget xs).value := by
  simp only [FreshFinal,decidePrefix,restart,invoke_value]
  exact ⟨_,_,rfl,tour_fresh _ _ _ _ _ _ _⟩

theorem routed_fresh {o : Arms.Dag.Order I} {g : DenseRow o} {mode : Bool}
    {b : Backend A} {bids : List (Bid D I K)}
    {z : Result (Decision I D × Resolution D I K)}
    (h : Setup.Routed o g A S L φ width depth cap batch limit mode b bids z) :
    FreshFinal z.value.1 := by
  obtain ⟨_,_,q,⟨v,_,y,_,rfl⟩,rfl⟩ := h
  exact last_trial _ _ _ _ _ _

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
