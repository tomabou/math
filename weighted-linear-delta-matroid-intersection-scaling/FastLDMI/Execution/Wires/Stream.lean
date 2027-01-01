import FastLDMI.Execution.Wires.Service

/-! # Dispatch with the typed drivers, in the order of the execution

The stream is the concatenation of one block for each operation.
Unit operations have singleton blocks. A call must execute a driver
at a label of the fixed book using the actual input at that site. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

open CallTree

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
    {j : Job} {l : List Token} {z : Listing.Label i}
    {e : Boundary.Op m i K} {v : Boundary.Stream m i K} {q : ProgramList b}
    {w : List Piece}

inductive Block (b : Book p) : Boundary.Op m i K → ProgramList b → Prop
  | outer (u) : Block b (.basic u) [.outer u]
  | line (u) : Block b (.instruction u) [.line u]
  | service {j z u} (d : Serves (atLabel b z) j u) : Block b (.service j) (emit b z u)

theorem block_iff : Block b e q ↔ Listing.Step b e q := by
  constructor
  · intro d
    cases d with
    | outer x => exact .outer x
    | line x => exact .line x
    | service h => exact .service (serves_iff.mp h)
  · intro d
    cases d with
    | outer x => exact .outer x
    | line x => exact .line x
    | service h => exact .service (serves_iff.mpr h)

def Drives (b : Book p) (w : List Piece) (q : ProgramList b) : Prop :=
  ∃ v : Boundary.Stream m i K, Boundary.Replay p w v ∧
    ∃ blocks, List.Forall₂ (Block b) v blocks ∧ q = blocks.flatten

theorem flatten {blocks : List (ProgramList b)} (h : List.Forall₂ (Block b) v blocks) :
    Listing.Stream b v blocks.flatten := by
  induction h with
  | nil => exact .nil
  | cons d _ ih => exact .cons (block_iff.mp d) ih

theorem partition (h : Listing.Stream b v q) :
    ∃ blocks, List.Forall₂ (Block b) v blocks ∧ q = blocks.flatten := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons e s u v d _ ih =>
    obtain ⟨l,a,rfl⟩ := ih
    exact ⟨u::l,.cons (block_iff.mpr d) a,rfl⟩

theorem drives_iff : Drives b w q ↔ Listing.Executes b w q := by
  constructor
  · rintro ⟨v,r,blocks,h,rfl⟩
    exact ⟨v,r,flatten h⟩
  · rintro ⟨v,r,h⟩
    exact ⟨v,r,partition h⟩

end
end FastLDMI.Wires
