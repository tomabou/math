import FastLDMI.ServiceSteps.Concrete

/-! # A matching sequence of results and a matching sequence of exact fees -/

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

theorem fine_each (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (q : Transcript n x y K) :
    (elaborate a test n x y q).map (unitCost a test n x y) =
      (unfoldCalls a test n x y q).map (block a test n x y) := by
  letI := test.equality
  let p := (machine a).selected K n x y
  let s := install a.property K n x y
  change (q.map (enterWord p s)).map (unitCost a test n x y) =
    (q.map (executeWord p s)).map (block a test n x y)
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply,enter_eq]
  exact (lower_exact p s (executeWord p s w).trace).1

theorem fine_all (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (q : Transcript n x y K) :
    (elaborate a test n x y q).map ResultBlock.answer =
      responses (unfoldCalls a test n x y q) ∧
    (∀ v ∈ code (elaborate a test n x y q), lowered v = true) ∧
    bill a test n x y (code (elaborate a test n x y q)) =
      cost a test n x y (trace (unfoldCalls a test n x y q)) := by
  letI := test.equality
  let p := (machine a).selected K n x y
  let s := install a.property K n x y
  obtain ⟨u,v⟩ := enter_all p s q
  refine ⟨u,?_,?_⟩
  · change ∀ v ∈ code (enterAll p s q), lowered v = true
    rw [v]
    exact (lower_exact p s _).2
  rw [bill_eq,fine_each,total]

end
end FastLDMI.ServiceSteps
