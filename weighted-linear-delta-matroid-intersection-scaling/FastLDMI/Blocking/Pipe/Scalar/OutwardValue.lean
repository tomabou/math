import FastLDMI.Blocking.Pipe.Scalar.DecodeMask

/-! Correctness of the charged sweep against a semantic derivation. -/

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
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

theorem whole_sub (S L U : Finset I) (φ : I → I) :
    whole (fiber (L \ S) φ) U ⊆ L \ S := by
  intro i h
  obtain ⟨j,_,t⟩ := mem_biUnion.mp h
  exact (mem_filter.mp t).1

theorem outward_value (sorted : SortedRows o) (t : Tri A)
    (r : Pipe.Decode A S (fiber (L \ S) φ) aPlan M U m) :
    (outward o δ A (L \ S) φ aPlan M).value = U := by
  induction r with
  | base => simp only [outward,invoke_value,takeRow_pair]
  | add _ ih => simp only [outward,ih,takeRow_value]
  | skip u _ ih =>
    simp only [outward,collect_whole,contained_axis,u,if_true,ih]
  | @fetch W F y q M N V n u p _ ih =>
    simp only [outward,collect_whole,contained_axis,u,if_false,invoke_value,ih]
    exact congrArg (N ∪ ·)
      ((pathRun_value sorted t (inter_subset_left.trans (whole_sub S L W φ))).unique t p)

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
