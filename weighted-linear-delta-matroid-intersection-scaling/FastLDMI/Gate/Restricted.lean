import FastLDMI.Gate.PublicLaw
import FastLDMI.Gate.Route.Public

/-! # Lifting the evidence from a complete restricted run -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 580000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}

theorem restricted {g : Hardware} (v : g.Valid) (test : ZeroOracle z) (sk : IsSkew J) :
    letI := test.equality
    ∃ Q : Program, Q.degree = g.degree ∧ Q.matrices = g.kernels ∧
      Q.selected K n x y = Gate.chosen v K n x y ∧
      ∃ w k, Q.Physical test J w k := by
  letI := test.equality
  obtain ⟨p,rfl⟩ := v
  exact ⟨protectedProgram p,rfl,rfl,protected_eq p K n x y,termination p test sk⟩

theorem batches (sk : IsSkew J) {f : (machine a).Calls test n x y}
    (d : (machine a).routed test J s f) :
    letI := test.equality
    ∀ t r y', Console.Activity.command t r .batch y' ∈ Console.route (machine a) f →
      ∃ v, r.extra = some v ∧ accepted (Gate.chosen a.property K n x y) r.digits (r.mem,v) := by
  letI := test.equality
  obtain ⟨Q,j,i,w,u,k,h⟩ := restricted a.property test sk
  have sub : narrower (Q.selected K n x y) ((machine a).selected K n x y) := by
    rw [w]
    exact (testedBook a K n x y).sub
  have m := Route.forced (P:=machine a) j i sk h (compiled_rigid a) d (execute_mono sub)
  intro t r y' e
  obtain ⟨k',g⟩ := m.2.2 t r .batch y' e
  rw [w] at g
  exact extract g

end
end FastLDMI.Gate
