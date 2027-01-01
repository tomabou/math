import FastLDMI.Execution.Wires.Stream

/-! # Conservation of time for each contiguous block, in order -/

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

theorem Block.time_eq (h : Block b e q) : time q = Boundary.cost p e := by
  cases h with
  | outer => rfl
  | line u => cases u <;> rfl
  | service d =>
    rw [emit_cost]
    exact paid d

theorem block_times {blocks : List (ProgramList b)} (h : List.Forall₂ (Block b) v blocks) :
    blocks.map time = v.map (Boundary.cost p) ∧ time blocks.flatten = Boundary.total p v := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons d _ ih =>
    constructor
    · rw [List.map_cons,List.map_cons,d.time_eq,ih.1]
    · rw [List.flatten_cons,time_append,d.time_eq,ih.2]
      rfl

structure Detailed (b : Book p) (w : List Piece) (q : ProgramList b) : Prop where
  allSlots : ∀ z, Implements (atLabel b z)
  blocks : ∃ v : Boundary.Stream m i K, Boundary.Replay p w v ∧
    ∃ xs, List.Forall₂ (Block b) v xs ∧ q = xs.flatten ∧
      xs.length = v.length ∧ xs.map time = v.map (Boundary.cost p) ∧
      time q = (xs.map time).sum ∧ (xs.map time).sum = duration w

theorem detailed_iff : Detailed b w q ↔ Listing.Executes b w q := by
  rw [← drives_iff]
  constructor
  · intro h
    obtain ⟨v,u,xs,d,e,_⟩ := h.blocks
    exact ⟨v,u,xs,d,e⟩
  · rintro ⟨v,u,xs,d,rfl⟩
    obtain ⟨a,c⟩ := block_times d
    exact ⟨fun _ => implements _,v,u,xs,d,rfl,d.length_eq.symm,a,
      c.trans (congrArg List.sum a.symm),(congrArg List.sum a).trans u.exact⟩

end
end FastLDMI.Wires
