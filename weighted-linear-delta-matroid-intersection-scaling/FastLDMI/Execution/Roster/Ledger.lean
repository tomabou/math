import FastLDMI.Execution.Roster.Calls
import FastLDMI.Execution.Roster.Balance
import FastLDMI.Execution.Roster.Lower

/-! # Recovering every procedural block directly from the main log -/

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

def Itemized (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (q : Transcript n x y K) :=
  letI := test.equality
  Calls ((machine a).selected K n x y) (action a K n x y) r.operations q

theorem itemized (e : Evaluates a test J s r) (d : Executes a test J t q) :
    Itemized a test r q := by
  letI := test.equality
  obtain ⟨u,h,k⟩ := d
  obtain ⟨_,g,_,_,p,_⟩ := (Console.native e).2.2 _ _ h
  rw [← k]
  exact (exact_action a K n x y).calls (standard a K n x y) g p

structure Ledger (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) : Prop
    extends Certified a test J s r where
  accounting : ∀ t q, Executes a test J t q → Balance a test r q
  itemization : ∀ t q, Executes a test J t q →
    Itemized a test r q ∧ Instructions a test r (tokens a test n x y q)

theorem ledger (hk : IsSkew J) (e : Evaluates a test J s r) :
    Ledger a test J s r :=
  ⟨certified hk e,fun _ _ u => balance e u,fun _ _ u => ⟨itemized e u,instructions e u⟩⟩

end
end FastLDMI.Roster
