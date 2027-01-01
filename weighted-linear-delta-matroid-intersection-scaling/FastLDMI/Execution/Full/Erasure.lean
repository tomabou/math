import FastLDMI.Execution.Full.Transfer

/-! # The finite parameters used for all inputs preserve the operational clock -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 290000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s u : LDMI.Result n x y}

theorem Runs.safe {l : RunLog a test n x y} (h : IsSkew J) (u : Runs a test J s l) :
    Operational.Safe (P:=compiled a) (test:=test) J l := by
  refine ⟨u.overhead,u.signed_bound h,?_⟩
  intro x e
  obtain ⟨f,_,g⟩ := u.exact_division h e
  exact ⟨f,g⟩

theorem executes_iff_evaluates (a : IntegerAlgorithm) (test : ZeroOracle z)
    {J : IntegerInput n x y K} (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost :=
  Operational.cost_preserved (compiled_stable a) test h s t

end
end FastLDMI

