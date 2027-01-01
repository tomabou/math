import FastLDMI.Execution.Roster.Select
import FastLDMI.Execution.Roster.Cuts

/-! # The fixed word alphabet of the deployed integer program -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Roster
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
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

/-- This cost is defined on code-independent symbols. It uses only the
chosen algorithm, the field operations, zero test and dimensions. -/
def charge (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :
    Symbol n x y K → ℕ :=
  letI := test.equality
  fee ((machine a).selected K n x y) (action a K n x y)

def elapsed (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (l : Transcript n x y K) := (l.map (charge a test n x y)).sum

def words (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :
    Words a test n x y ≃ Transcript n x y K :=
  letI := test.equality
  (exact_action a K n x y).many

def Executes (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (q : Transcript n x y K) :=
  ∃ u, Console.Executes a test J s u ∧ words a test n x y u = q

theorem charge_eq (u : Words a test n x y) :
    elapsed a test n x y (words a test n x y u) = cost a test u := by
  letI := test.equality
  exact (exact_action a K n x y).time u

end
end FastLDMI.Roster
