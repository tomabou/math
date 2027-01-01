import FastLDMI.Execution.Roster.Totals
import FastLDMI.Execution.Roster.Certified

/-! # A uniform three-way accounting theorem for the actual execution -/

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

def serviceTime (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (q : Transcript n x y K) : ℕ :=
  letI := test.equality
  pay (action a K n x y) q

def otherTime (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (q : Transcript n x y K) : ℕ :=
  letI := test.equality
  ordinary ((machine a).selected K n x y) q

/-- The factor multiplying the number of phases depends on the fixed
program alone. Its proof uses the bounds of the individual arithmetic
control codes, including the exponentiation loop. -/
structure Balance (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (q : Transcript n x y K) : Prop where
  requests : (jobs r.operations).length ≤ countPhases q
  positive : countPhases q ≤ serviceTime a test n x y q
  overhead : countControls q ≤ (50 + 5 * a.val.degree) * countPhases q
  requestsTime : countControls q + serviceTime a test n x y q =
    ((jobs r.operations).map Job.ticks).sum
  total : r.cost = otherTime a test n x y q + countControls q + serviceTime a test n x y q

theorem balance (e : Evaluates a test J s r) (d : Executes a test J t q) :
    Balance a test r q := by
  letI := test.equality
  let p := (machine a).selected K n x y
  let f := action a K n x y
  have k : Layout p f r.operations q := scheduled e d
  obtain ⟨i,j,c⟩ := k.census
  obtain ⟨_,g,_,pos,_⟩ := information e d
  exact ⟨i,phase_floor (p:=p) (f:=f) q pos,j,c,g.trans (total_fee p f q)⟩

end
end FastLDMI.Roster
