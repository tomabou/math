import FastLDMI.Execution.Roster.Execution

/-! # Determinism and exact observable cost for the code-independent alphabet -/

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

theorem single (e : Executes a test J s q) (d : Executes a test J t l) :
    s = t ∧ q = l := by
  obtain ⟨u,f,g⟩ := e
  obtain ⟨v,h,i⟩ := d
  obtain ⟨b,c⟩ := Console.single f h
  exact ⟨b,g.symm.trans ((congrArg (words a test n x y) c).trans i)⟩

theorem equivalent (a : IntegerAlgorithm) (test : ZeroOracle z) (h : IsSkew J)
    (s : LDMI.Result n x y) (k : ℕ) :
    FastLDMI.Executes a test J s k ↔ ∃ q, Executes a test J s q ∧ k = elapsed a test n x y q := by
  refine (Console.equivalent a test h s k).trans ⟨?_,?_⟩
  · intro e
    obtain ⟨u,d,g⟩ := e
    exact ⟨_,⟨u,d,rfl⟩,g.trans (charge_eq u).symm⟩
  · intro e
    obtain ⟨q,⟨u,d,g⟩,k⟩ := e
    exact ⟨u,d,k.trans ((congrArg (elapsed a test n x y) g.symm).trans (charge_eq u))⟩

end
end FastLDMI.Roster
