import FastLDMI.Execution.Listing.Equivalence

/-! # Retyping the same stored operands

A proof of equality of entire service tables only changes the index of
each word. No conversion of stored arguments, result computation, or
materialization of an additional command is involved. -/

namespace FastLDMI.Audit.ListingErase
open Listing
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] {m i : ℕ} {p : Global.Bank m i K}
    {b c : Subcalls.Book p}

def sameWord (e : b = c) (q : Instruction b) : Instruction c := e ▸ q
def sameList (e : b = c) (q : ProgramList b) : ProgramList c := e ▸ q

theorem sameWord_ticks (e : b = c) (q : Instruction b) :
    (sameWord e q).ticks = q.ticks := by cases e; rfl

theorem sameWord_lower (e : b = c) (q : Instruction b) :
    (sameWord e q).lower = q.lower := by cases e; rfl

theorem words_as_map (e : b = c) (q : ProgramList b) :
    sameList e q = q.map (sameWord e) := by
  cases e
  change q = q.map id
  exact (List.map_id _).symm

theorem words_exact (e : b = c) (q : ProgramList b) :
    (sameList e q).map Instruction.ticks = q.map Instruction.ticks ∧
    lower (sameList e q) = lower q ∧ (sameList e q).length = q.length ∧
    sameList e.symm (sameList e q) = q := by
  cases e
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem retype (e : b = c) (q : ProgramList b) (w : List CallTree.Piece) :
    Listing.Executes b w q ↔ Listing.Executes c w (sameList e q) := by cases e; rfl

end
end FastLDMI.Audit.ListingErase
