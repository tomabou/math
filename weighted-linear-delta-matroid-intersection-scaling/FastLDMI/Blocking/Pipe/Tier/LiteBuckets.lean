import FastLDMI.Blocking.Pipe.Tier.LitePeak

/-! One initialization and a single pass over addresses in increasing order build reverse lists of public names for each current key. -/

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

variable {σ : X → X} {f : X → List X}

def bucket (σ : X → X) (Z : Finset X) (u : X) (l : List X) :=
  (l.filter (fun i => decide (i ∈ Z ∧ σ i = u))).reverse

def push (σ : X → X) (Z : Finset X) (f : X → List X) (i : X) :=
  if i ∈ Z then Function.update f (σ i) (i::f (σ i)) else f

theorem build_fold (l : List X) (i : X) :
    l.foldl (push σ Z) f i = bucket σ Z i l ++ f i := by
  induction l generalizing f with
  | nil => simp [bucket]
  | cons a l ih =>
    simp only [List.foldl_cons,ih]
    by_cases h : a ∈ Z
    · by_cases e : σ a = i
      · subst i;simp [bucket,push,h]
      simp [bucket,push,h,e,Function.update_apply,Ne.symm e]
    simp [bucket,push,h]

def Sorted (d : Arms.Dag.Order X) := d.axis.indices.Pairwise (· < ·)

theorem bankSorted (n cap : ℕ) : Sorted (Bank.order n cap) :=
  List.pairwise_lt_finRange _

/-- Costs include initialization to nil, index loads and tests, allocating
a cons cell, and the single pointer update for each public address. -/
def build (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) : Result (X → List X) :=
  ⟨d.axis.indices.foldl (push σ Z) (fun _ => []),
    2*callWith 4+produce 1 + d.axis.len*(store1+test1+3*fetch1+test1+
      readNode 2+produce 2+store1+pass1)⟩

theorem build_eq (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (i : X) :
    (build d σ Z).value i = bucket σ Z i d.axis.indices := by
  simp [build,build_fold]

theorem mem_build [Fintype X] :
    b ∈ (build d σ Z).value a ↔ b ∈ Z ∧ σ b = a := by
  have m : b ∈ d.axis.indices := List.mem_toFinset.mp (by simp [Axis.complete])
  simp [build_eq,bucket,m]

theorem build_order (h : Sorted d) (σ : X → X) (Z : Finset X) (i : X) :
    ((build d σ Z).value i).Pairwise (· > ·) := by
  rw [build_eq,bucket,List.pairwise_reverse]
  exact List.Pairwise.filter _ h

theorem build_cost (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) :
    (build d σ Z).cost ≤ 32*(d.axis.len+1) := by
  simp only [build]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

