import FastLDMI.ServiceSteps.Equality

/-! # The original output sequence and a positive charge for each block -/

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

structure Aligned (a : IntegerAlgorithm) (test : ZeroOracle z)
    (r : ExecutionLog a test n x y) (q : Transcript n x y K) : Prop where
  responses_eq : responses (unfoldCalls a test n x y q) =
    (Roster.tokens a test n x y q).map Movement.observe
  lengths : (unfoldCalls a test n x y q).length = q.length
  positive : ∀ f ∈ unfoldCalls a test n x y q, 0 < block a test n x y f
  total_eq : cost a test n x y (trace (unfoldCalls a test n x y q)) =
    Movement.time (Movement.tokens a test n x y q)
  ceiling : cost a test n x y (trace (unfoldCalls a test n x y q)) ≤ r.cost

theorem aligned (e : Evaluates a test J s r) (d : Roster.Executes a test J t q) :
    Aligned a test r q := by
  obtain ⟨v,h⟩ := exact_each a test n x y q
  have g := Movement.receipt e d
  have b := exact_sum a test n x y q
  refine ⟨v.trans g.observed.agreement,?_,?_,b,b.trans_le g.count⟩
  · simp only [unfoldCalls,stream,List.length_map]
  intro f hf
  have mem := List.mem_map_of_mem (f:=block a test n x y) hf
  rw [h] at mem
  obtain ⟨y,hy,k⟩ := List.mem_map.mp mem
  exact (g.observed.paid y hy).trans_eq k

end
end FastLDMI.ServiceSteps
