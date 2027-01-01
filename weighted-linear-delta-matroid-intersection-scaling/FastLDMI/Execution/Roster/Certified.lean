import FastLDMI.Execution.Roster.Layout
import FastLDMI.Execution.Roster.Standard
import FastLDMI.Execution.Roster.Detail

/-! # Per-run scheduling of all service loops -/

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

def Scheduled (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (q : Transcript n x y K) :=
  letI := test.equality
  Layout ((machine a).selected K n x y) (action a K n x y) r.operations q

theorem scheduled (e : Evaluates a test J s r) (d : Executes a test J t q) :
    Scheduled a test r q := by
  letI := test.equality
  obtain ⟨u,h,k⟩ := d
  obtain ⟨_,g,_,_,p,_⟩ := (Console.native e).2.2 _ _ h
  rw [← k]
  exact (exact_action a K n x y).layout (standard a K n x y) g p

/-- The same execution log supports both the exact arithmetic accounting
and the per-call profile for the two loops. -/
structure Certified (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) : Prop
    extends Detailed a test J s r where
  calls : ∀ t q, Executes a test J t q → Scheduled a test r q

theorem certified (hk : IsSkew J) (e : Evaluates a test J s r) :
    Certified a test J s r :=
  ⟨detailed hk e,fun _ _ u => scheduled e u⟩

end
end FastLDMI.Roster
