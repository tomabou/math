import FastLDMI.Blocking.Pipe.Scalar.Sections

/-! A screen is the physical cross-slab survey, diagonal low-rank data, and fixed row geometry for one DAG. The truth set used in the verification need not be available to its algorithm. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

structure Screen (n ℓ N : ℕ) (V W K : Type) where
  layout : Layout n ℓ N
  table : Survey N V W K
  data : LocalData (Fin N) K
  steps : ℕ

def PathSet (M : Table N K) (P S R : Finset (Fin N)) :=
  S ⊆ R ∧ R ⊆ P ∧
    (∀ j ∈ P \ S, j ∈ R ↔ ∃ i ∈ R, M j i ≠ 0) ∧
    ∀ j ∈ P \ S, ∀ i ∈ R, M j i ≠ 0 → i < j

namespace Screen
variable (s : Screen n ℓ N V W K)

def slab (j : Fin ℓ) : Activation.Readout n (Fin N) K := ⟨s.layout.site j,s.data⟩

def inquiry (j : Fin ℓ) (Z : Finset (Fin N)) : Inquiry n N V W K :=
  ⟨{ s.table with active := fun i => decide (i ∈ Z) },n*j.val,s.steps,s.layout.end_le j⟩

theorem slot_eq (j : Fin ℓ) (Z : Finset (Fin N)) :
    (s.inquiry j Z).slot = s.layout.site j := rfl

structure Good (P S R : Finset (Fin N)) : Prop where
  paths : PathSet s.table.value P S R
  diagonal : ∀ j ∈ P \ S, ∀ i ∈ R, s.layout.block i = s.layout.block j →
    s.data.base j i + ((s.data.terms j).map (fun b => b.1 i * b.2 j)).sum = s.table.value j i

structure Price (t δ r : ℕ) : Prop where
  cost : s.table.Cost t δ
  steps : 0 < s.steps
  enough : N ≤ s.table.width*s.steps
  scale : Inquiry.scale s.table.group n r ≤ 8*(t*s.steps)
  small : n ≤ s.steps*s.table.group
  shallow : ∀ i, (s.data.terms i).length ≤ r

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
