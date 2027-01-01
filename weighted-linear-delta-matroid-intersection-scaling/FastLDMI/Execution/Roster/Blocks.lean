import FastLDMI.Execution.Roster.Single

/-! # Exact and unambiguous boundaries for all original pseudocode operations -/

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

def Blocks (a : IntegerAlgorithm) (test : ZeroOracle z) (r : ExecutionLog a test n x y)
    (q : Transcript n x y K) :=
  ∃! v : List (Transcript n x y K), q = v.flatten ∧
    v.map (elapsed a test n x y) = r.operations.map Piece.ticks

theorem blocks (u : Words a test n x y) (d : Wires.Traces a test r u)
    (e : letI := test.equality; ∀ w ∈ u, 0 < w.ticks) :
    Blocks a test r (words a test n x y u) := by
  letI := test.equality
  obtain ⟨l,_,k,_,t,_⟩ := d.parts
  exact (exact_action a K n x y).partition u e l k _ t

theorem information (e : Evaluates a test J s r) (d : Executes a test J t q) :
    t = s ∧ r.cost = elapsed a test n x y q ∧
    Blocks a test r q ∧
    (∀ v ∈ q, 0 < charge a test n x y v) ∧ q.length ≤ r.cost := by
  letI := test.equality
  obtain ⟨u,h,g⟩ := d
  have h₁ := exact_action a K n x y
  obtain ⟨k,b,c,_,f,l⟩ := (Console.native e).2.2 _ _ h
  rw [← g]
  exact ⟨k,c.trans (charge_eq u).symm,blocks u b f,h₁.positive u f,(h₁.count u).le.trans l⟩

end
end FastLDMI.Roster
