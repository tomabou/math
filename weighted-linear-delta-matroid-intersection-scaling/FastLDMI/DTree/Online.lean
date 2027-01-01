import FastLDMI.DTree.Buffer
import FastLDMI.DTree.Dense
import FastLDMI.DTree.Protocol

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The metered child loop

The parent provides, for each child, a solver from a single vector
test to a support and a line response. Only the solvers corresponding
to entries on the processing list are actually called.
-/

structure Answer (V K : Type) where
  chosen : Finset V
  ray : V → K

abbrev Replies (g : V → I) (K : Type) := ∀ j, Answer (Part g j) K

def signals (x : Replies g K) : Signals g K := fun j => (x j).ray

def choices (x : Replies g K) := paste g (fun j => (x j).chosen)

abbrev Child (V K : Type) := (V → K) → MM.Result (Answer V K)
abbrev Children (g : V → I) (K : Type) := ∀ j, Child (Part g j) K

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}


structure Layout (g : V → I) (T R : Type) where
  slots : Index (Slots T I R)
  rows : ∀ j, Index (Part g j)
  lookup : ∀ j, Part g j → R

structure State (g : V → I) (T K R : Type) where
  table : Pack (Slots T I R) K
  replies : Replies g K

variable {p : Layout g T R} {x y : State g T K R}

def query (p : Layout g T R) (x : State g T K R) (j : I) :=
  (p.rows j).fill 0 fun i =>
    let u := entry x.table.base (old T R j) (raw T I (p.lookup j i)) x.table.patches
    ⟨u.value,u.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.jump,.write]⟩

omit [Fintype V] [Fintype I] [Fintype T] [Fintype R] [DecidableEq I] [DecidableEq T] [DecidableEq R] in
theorem query_spec (p : Layout g T R) (x : State g T K R) (j : I) :
    (query p x j).value = trial (p.lookup j) x.table.current ∧
    (query p x j).cost ≤ 8+(25+26*x.table.patches.length)*(p.rows j).len := by
  have w := Index.fill_spec (n:=18+26*x.table.patches.length) (p.rows j) 0
    (fun i =>
      let u := entry x.table.base (old T R j) (raw T I (p.lookup j i)) x.table.patches
      ⟨u.value,u.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
        .read,.read,.jump,.write]⟩)
    (trial (p.lookup j) x.table.current) (fun _ => rfl)
    (by intro i; simp only [entry_cost,steps,List.length_cons,List.length_nil]; omega)
  exact ⟨w.1,w.2.trans (by apply le_of_eq;ring)⟩

variable [DecidableEq K]

def finish (p : Layout g T R) (g₀ : Kernels) (b : ℕ) (x : State g T K R)
    (j : I) (z : Answer (Part g j) K) : Result (State g T K R) :=
  let r := Batch.populate p.slots (p.rows j) (fresh T R j)
    (coordinates T I (p.lookup j)) z.ray x.table
  let q := Buffer.advance p.slots g₀ b r.value (old T R j) (fresh T R j)
  ⟨⟨q.value,Function.update x.replies j z⟩,
    r.cost+q.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.write,.write,.write]⟩

def step (p : Layout g T R) (g₀ : Kernels) (b : ℕ) (ask : Children g K)
    (x : State g T K R) (j : I) : Result (State g T K R) :=
  let t := query p x j
  let y := ask j t.value
  let n := finish p g₀ b x j y.value
  ⟨n.value,t.cost+y.cost+n.cost+steps [.read,.read,.read,.jump,.read,.read,.read,
    .jump,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

def run (p : Layout g T R) (g₀ : Kernels) (b : ℕ) (ask : Children g K) :
    State g T K R → List I → Result (State g T K R)
  | x, [] => ⟨x,steps [.read,.jump,.read,.write]⟩
  | x, j::l =>
    let t := step p g₀ b ask x j
    let z := run p g₀ b ask t.value l
    ⟨z.value,t.cost+z.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.jump,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

end Online

end
end FastLDMI.DTree
