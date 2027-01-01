import FastLDMI.Execution.Roster.Blocks

/-! # Simultaneous output, positive instruction costs and unique partition -/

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

/-- The domain of the unique word stream depends only on the field
and dimensions. The program and zero test select the computations,
never the cost annotations of a supplied stream. -/
structure Detailed (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (r : ExecutionLog a test n x y) : Prop where
  unique : ∃! o : LDMI.Result n x y × Transcript n x y K, Executes a test J o.1 o.2
  issued : ∃ q, Executes a test J s q
  observable : ∀ t k, FastLDMI.Executes a test J t k ↔
    ∃ q, Executes a test J t q ∧ k = elapsed a test n x y q
  exact : ∀ t q, Executes a test J t q →
    t = s ∧ r.cost = elapsed a test n x y q ∧
    Blocks a test r q ∧
    (∀ v ∈ q, 0 < charge a test n x y v) ∧ q.length ≤ r.cost

theorem detailed (hk : IsSkew J) (e : Evaluates a test J s r) :
    Detailed a test J s r := by
  obtain ⟨u,h,_⟩ := Console.forward e
  have x : Executes a test J s (words a test _ _ _ u) := ⟨u,h,rfl⟩
  refine ⟨⟨(s,_),x,?_⟩,⟨_,x⟩,equivalent a test hk,fun _ _ d => information e d⟩
  rintro ⟨t,w⟩ k
  exact Prod.ext (single k x).1 (single k x).2

end
end FastLDMI.Roster
