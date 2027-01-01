import FastLDMI.Audit.ListingErase.Select
import FastLDMI.Audit.ListingErase.Retype

/-! # The alternate public execution and the original operationCount

The retyping of a word or a list is transport along equality. The
underlying list is the same list. No additional traversal or validity
test is part of executing the program. -/

namespace FastLDMI.Audit.ListingErase
open LDMI Global Global.Concrete ChoiceErase Listing
open Blocking.Tree.BandInput
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    (a : IntegerAlgorithm) (test : ZeroOracle z)

def machine : Program :=
  directProgram (a.val.fill Swift.physicalReader TS2.Plant.code TS2.Plant.valid) a.property

abbrev Words (n x y : ℕ) :=
  letI := test.equality
  Listing.ProgramList (clockBook a K n x y)

def same (q : OperandList a test n x y) : Words a test n x y :=
  letI := test.equality
  sameList (clockBook_eq a K n x y).symm q

def back (q : Words a test n x y) : OperandList a test n x y :=
  letI := test.equality
  sameList (clockBook_eq a K n x y) q

def cost (q : Words a test n x y) :=
  letI := test.equality
  Listing.time q

def conducts (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (q : Words a test n x y) : Prop :=
  letI := test.equality
  ∃ r : (machine a).Transcript test n x y, (machine a).executes test J s r ∧
    Listing.Executes (clockBook a K n x y) r.operations q

/-- A single reusable table equality covers the value and cost of every
installed command at every address, also outside the valid domain. -/
theorem charges (q : OperandList a test n x y) :
    letI := test.equality
    (same a test q).map Instruction.ticks = q.map Instruction.ticks ∧
    lower (same a test q) = lower q ∧
    (same a test q).length = q.length ∧ back a test (same a test q) = q := by
  letI := test.equality
  exact words_exact (clockBook_eq a K n x y).symm q

theorem inverse (q : Words a test n x y) :
    same a test (back a test q) = q := by
  letI := test.equality
  exact (words_exact (clockBook_eq a K n x y) q).2.2.2

theorem count_eq (q : OperandList a test n x y) :
    operationCount a test q = cost a test (same a test q) := by
  letI := test.equality
  exact congrArg List.sum (charges a test q).1.symm

theorem operates_iff (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (q : OperandList a test n x y) :
    Operates a test J s q ↔ conducts a test J s (same a test q) := by
  letI := test.equality
  apply exists_congr
  intro r
  exact and_congr Iff.rfl (retype (clockBook_eq a K n x y).symm q r.operations)

theorem executes_iff {J : IntegerInput n x y K} (sk : IsSkew J)
    (s : LDMI.Result n x y) (t : ℕ) :
    FastLDMI.Executes a test J s t ↔
      ∃ q : Words a test n x y, conducts a test J s q ∧ t = cost a test q := by
  rw [executes_iff_operates a test sk]
  constructor
  · rintro ⟨q,u,v⟩
    exact ⟨_,(operates_iff a test J s q).mp u,v.trans (count_eq a test q)⟩
  · rintro ⟨q,u,v⟩
    refine ⟨back a test q,?_,?_⟩
    · rwa [operates_iff,inverse]
    rwa [count_eq,inverse]

end
end FastLDMI.Audit.ListingErase
