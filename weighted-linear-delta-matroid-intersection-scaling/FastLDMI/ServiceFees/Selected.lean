import FastLDMI.ServiceFees.Positive

/-! # The actual table supplied by the algorithm -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Transcript n x y K}

theorem fee_pos (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (v : Op n x y K) : 0 < fee a test n x y v := by
  letI := test.equality
  exact price_positive (Boundary.compiled_productive a K n x y) (install a.property K n x y) v

theorem ticks_pos (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (v : Symbol n x y K) : 0 < ticks a test n x y v := by
  letI := test.equality
  exact charge_positive (Boundary.compiled_productive a K n x y) (install a.property K n x y) v

end
end FastLDMI.ServiceSteps
