import FastLDMI.Tier.Install.Mask

/-! # Read-only views of a shared contact table

The cross-child table at every branch shares the single matrix of
first-meeting entries. A descriptor consists of exactly two pointers,
to the array of child labels and to the array of row pointers. The latter
always points to a fully materialized matrix. The following read protocol
charges each individual dereference. It fits within the ordinary matrix
read budget. No descriptor contains a pointer to another descriptor.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {z : Bin V K} {b : Bed V K} {c : V → Twig V K}


structure View (V K : Type) where
  labels : V → V
  table : Matrix V V K

namespace View

/-- The row and column have already been evaluated at a call to cell. -/
inductive Fetch (V K : Type) where
  | zero
  | row (i j : V)
  | branch (i j : V) (same other : Fetch V K)

/-- A branch reads the label pointer and the two labels and makes one
comparison. A row lookup reads the table pointer, the row pointer, and
one field entry. -/
def Fetch.run (d : View V K) : Fetch V K → K × ℕ
  | .zero => (0,1)
  | .row i j => (d.table i j,1 + 1 + 1)
  | .branch i j same other =>
    let y := if d.labels i = d.labels j then same.run d else other.run d
    (y.1,1 + 1 + 1 + 1 + y.2)

def request (K : Type) (i j : V) : Fetch V K := .branch i j .zero (.row i j)

def value (d : View V K) : Matrix V V K := Matrix.of fun i j => ((request K i j).run d).1

omit [Fintype V] in
theorem fetch (d : View V K) (i j : V) :
    ((request K i j).run d).1 = (Pulse.cell d.value i j).val ∧
      ((request K i j).run d).2 ≤ (Pulse.cell d.value i j).time := by
  refine ⟨rfl,?_⟩
  rw [cell_time]
  simp only [request,Fetch.run]
  split <;> dsimp <;> decide

omit [Fintype V] in
theorem value_eq (d : View V K) : d.value = remainder d.labels d.table := by
  ext i j
  by_cases y : d.labels i = d.labels j <;>
    simp [value,request,Fetch.run,remainder,Sectional.diagonal,y]

/-- Allocate a descriptor. The semantic matrix is read via fetch. -/
def attach (m : V → V) (A : Matrix V V K) : Pulse (Matrix V V K) := do
  let q ← ref m
  let X ← ref A
  let d ← ref (View.mk q X)
  ref d.value

omit [Fintype V] in
theorem attach_val (g : V → V) (A : Matrix V V K) :
    (attach g A).val = remainder g A := value_eq ⟨g,A⟩

omit [Fintype V] in
theorem attach_time (g : V → V) (A : Matrix V V K) :
    (attach g A).time = 7 := rfl

end View

end
end FastLDMI.Tier.Install
