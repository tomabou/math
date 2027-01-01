import FastLDMI.Execution.Roster.Detail

/-! # Recovering the computation tokens from the new symbols -/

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

def tokens (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (q : Transcript n x y K) : List Token :=
  letI := test.equality
  q.map (read ((machine a).selected K n x y) (action a K n x y))

theorem instructions (e : Evaluates a test J s r) (d : Executes a test J t q) :
    Instructions a test r (tokens a test n x y q) := by
  letI := test.equality
  obtain ⟨u,h,k⟩ := d
  have g := ((Console.native e).2.2 _ _ h).2.1
  have w := (Wires.driven e).2.2.2 u g
  apply instructions_iff_operands.mpr
  refine ⟨back a test u,(Wires.traces_back _).mp g,?_⟩
  rw [← k]
  exact w.2.2.1.symm.trans ((exact_action a K n x y).read_map u).symm

end
end FastLDMI.Roster
