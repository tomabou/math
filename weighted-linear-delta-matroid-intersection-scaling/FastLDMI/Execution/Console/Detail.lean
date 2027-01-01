import FastLDMI.Execution.Console.Native
import FastLDMI.Audit.Matoya.Public

/-! # Attaching the integer reductions to the same transcript -/

open LDMI
namespace FastLDMI.Console
open CallTree Global Global.Concrete Audit.ListingErase
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3900
set_option maxHeartbeats 450000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Words a test n x y}

/-- The controller body and the four integer reductions share the
execution log. No reduction term is counted twice. -/
structure Detailed (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) : Prop where
  generated : Native a test J s r
  time : ∀ s k, FastLDMI.Executes a test J s k ↔
    ∃ u, Executes a test J s u ∧ k = cost a test u
  reduction :
    letI := test.equality
    ∃! l : Audit.Matoya.Replay a test n x y,
      Audit.Matoya.Linked a test J s (Operational.erase r) l ∧
      Audit.Matoya.Interface J l ∧ l.Fits (Audit.Matoya.limit J) ∧
      r.cost = (Operational.erase r).setup.length + l.cost

theorem detailed (hk : IsSkew J) (e : Evaluates a test J s r) :
    Detailed a test J s r :=
  ⟨native e,equivalent a test hk,Audit.Matoya.evaluation hk e⟩

end
end FastLDMI.Console
