import FastLDMI.Execution.Stored.Evidence
import FastLDMI.Execution.Stored.Selected

/-! # Cache provenance and fixed width for general inputs -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}

theorem active (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :
    Active a test n x y := by
  letI := test.equality
  exact selected a K n x y

theorem evidence (k : IsSkew J) (e : Evaluates a test J s r) :
    Evidence a test J s r :=
  certify (active a test n x y) k e

end
end FastLDMI.Saved
