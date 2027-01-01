import FastLDMI.Invocation.Common

/-! # Specialization to the installed implementation -/

open LDMI
namespace FastLDMI.Invocation
open Global Global.Concrete UniformCost Blocking.Tree.BandInput
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 4500
set_option maxHeartbeats 500000
variable {ε : ℝ}

/-- The specialization at the standard interpretation is the actual
program, by definitional equality at all occurrences, including nested
callbacks. The two conversions do not inspect the finite settings. -/
def original (a : IntegerAlgorithm) : Algorithm standard := a

theorem original_text (a : IntegerAlgorithm) :
    text (original a) = listing a := rfl

theorem original_program (a : IntegerAlgorithm) :
    program standard (original a) = compiled a := rfl

theorem original_execution (a : IntegerAlgorithm)
    {K : Type} [Field K] {z : K → Bool} (test : ZeroOracle z)
    {n x y : ℕ} (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) :
    Lifted.FastLDMI.Executes standard (original a) test J s t ↔
      Executes a test J s t := Iff.rfl

/-- With fixed literals there is no second choice of a standard program. -/
theorem recover (a : IntegerAlgorithm) (b : Algorithm standard)
    (e : text b = listing a) : program standard b = compiled a := by
  have h : b = original a := text_injective (e.trans (original_text a).symm)
  rw [h,original_program]

end
end FastLDMI.Invocation
