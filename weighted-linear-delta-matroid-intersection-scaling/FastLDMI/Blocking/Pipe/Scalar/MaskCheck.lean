import FastLDMI.Blocking.Pipe.Scalar.ClimbPaid

/-! Primitive mask intersection and subset tests for decoding accepted plans. -/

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

def overlapCode (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    Code K (100*(d.len+1)) (fun x : Finset I × Finset I => x.1 ∩ x.2) := by
  let q := Code.input K ((Finset I × Finset I) × I)
  let l := q.first.first.mem d q.last
  let r := q.first.last.mem d q.last
  refine Code.asFunction (Code.cap (Code.mask d (l.conj r)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;ext;simp

def contained (U M : Finset I) : List I → Result Bool
  | [] => ⟨true,test1 + produce 1⟩
  | i::xs =>
    let r := contained U M xs
    ⟨(!decide (i ∈ U) || decide (i ∈ M)) && r.value,
      readNode 2+2*fetch1+3*test1+callWith 3+r.cost+produce 1⟩

theorem contained_value (xs : List I) :
    (contained U M xs).value = true ↔ ∀ i ∈ xs, i ∈ U → i ∈ M := by
  induction xs with
  | nil => simp [contained]
  | cons i xs ih =>
    simp [contained,ih]
    tauto

theorem contained_axis (d : Axis I) :
    (contained U M d.indices).value = true ↔ U ⊆ M := by
  rw [contained_value]
  exact ⟨fun h i m => h i (d.contains i) m,fun h _ _ m => h m⟩

theorem contained_time (U M : Finset I) (xs : List I) :
    (contained U M xs).cost ≤ 20*(xs.length+1) := by
  induction xs with
  | nil => simp only [contained];scalar_charges
  | cons i xs ih => simp only [contained,List.length_cons];scalar_charges

theorem collect_whole (K : Type) [Field K] [DecidableEq K] :
    (collect K o T φ U).value = whole (fiber T φ) U := by
  rw [collect_value]
  ext j
  simp only [whole,mem_biUnion,in_cluster,mem_image,fiber,mem_filter]
  grind

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
