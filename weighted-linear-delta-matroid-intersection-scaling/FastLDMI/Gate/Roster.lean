import FastLDMI.Gate.Restricted
import FastLDMI.Gate.Console.Series

/-! # All search arguments in a genuine input-driven execution -/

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

theorem issued {u : Words a test n x y} (sk : IsSkew J)
    (k : Console.Executes a test J s u) :
    letI := test.equality
    ∀ w ∈ u, admitted (Roster.exact_action a K n x y)
      (allowed (ServiceSteps.install a.property K n x y)) w := by
  letI := test.equality
  obtain ⟨f,d,q,l,p,e,rfl⟩ := k
  have h := (testedBook a K n x y).law
  rw [Console.prefix_exact.mp p]
  exact (Control.Law.events h _).append (Control.series h e (batches sk d))

theorem serviceWords (sk : IsSkew J) (k : Roster.Executes a test J s q) :
    letI := test.equality
    ∀ w ∈ q, access (allowed (ServiceSteps.install a.property K n x y)) w := by
  letI := test.equality
  obtain ⟨u,e,rfl⟩ := k
  intro w h
  change w ∈ u.map (Roster.exact_action a K n x y).emit at h
  obtain ⟨v,d,rfl⟩ := List.mem_map.mp h
  exact issued sk e v d

end
end FastLDMI.Gate
