import FastLDMI.RunProperties
import FastLDMI.Execution.ScalarBound.Public
import FastLDMI.Execution.ScalarBound.Outer

/-!
# Signed arithmetic as observed in the public execution record

Every primitive of the scaling controller satisfies the operand and
result bounds of `permits`. Its read and cursor operations are checked
against the number of labels. Every call is passed an array of individual
integers bounded by the same expression. This is an invariant of execution,
not a restriction on the permitted weights or on the field.
-/

open LDMI
namespace FastLDMI.Runs
open Operational Global.Concrete Reduction.Physical Scaling.ScalarBound

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 280000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : RunLog a test n x y}

theorem signed_bound (h : IsSkew J) (r : Runs a test J s l) :
    protects (envelope (inputSize n x y) (maxWeight J)) l.tape := by
  letI := test.equality
  let v := (install (compiled a) K n x y).pages
  have eq : v.multiplier = 64 := rfl
  have u := outer_range v (by rw [eq]; decide) h r.2
  intro e w
  exact (u e w).weaken (by rw [eq]; exact limit_le _ _ _ _)

theorem operands (h : IsSkew J) (r : Runs a test J s l)
    {o : Scaling.DigitSteps.Op} (e : Whole.Event.scaling (.unit o) ∈ l.tape) :
    permits (labels n x y)
      (2^19 * (64 * (421*inputSize n x y))^3 * (maxWeight J + 1)) o :=
  r.signed_bound h _ e

end FastLDMI.Runs

