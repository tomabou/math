import FastLDMI.ServiceSteps.Chosen

/-! # Both the output list and the cost list use one interpreter -/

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

theorem exact_each (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (q : Transcript n x y K) :
    responses (unfoldCalls a test n x y q) =
      (Movement.tokens a test n x y q).map Movement.observe ∧
    (unfoldCalls a test n x y q).map (block a test n x y) =
      (Movement.tokens a test n x y q).map Token.ticks := by
  letI := test.equality
  have h := stream_exact ((machine a).selected K n x y) (install a.property K n x y) q
  rw [install_eq] at h
  exact h

theorem total (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (l : List (Frame n x y K)) :
    cost a test n x y (trace l) = (l.map (block a test n x y)).sum := by
  letI := test.equality
  exact sum_trace ((machine a).selected K n x y) (install a.property K n x y) l

theorem exact_sum (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (q : Transcript n x y K) :
    cost a test n x y (trace (unfoldCalls a test n x y q)) =
      Movement.time (Movement.tokens a test n x y q) := by
  rw [total,(exact_each _ _ _ _ _ _).2]
  rfl

end
end FastLDMI.ServiceSteps
