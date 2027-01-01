import FastLDMI.Movement.Detailed
import FastLDMI.Movement.Harvest

/-! # Both observations and the pointwise complexity of the refined execution -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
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

/-- The same constant and the same ε remain valid after refinement.
The bound now applies directly to the operation list of the finer
interpreter. The comparison theorem applies even to unreachable arguments. -/
structure Bounded (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (r : ExecutionLog a test n x y) (C ε : ℝ) : Prop
    extends Detailed a test J s r where
  allArguments :
    letI := test.equality
    Coverage (action a K n x y) (Roster.action a K n x y)
  harvest :
    letI := test.equality
    HarvestPaid (action a K n x y)
  correct : ∀ t l, Runs a test J t l →
    IntegerSpec J t ∧
    (time l : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))

theorem bounded {C ε : ℝ} (hk : IsSkew J) (e : Evaluates a test J s r)
    (v : IntegerSpec J s)
    (b : (r.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))) :
    Bounded a test J s r C ε := by
  letI := test.equality
  have h := detailed hk e
  refine ⟨h,covers a K n x y,harvest_action a K n x y,?_⟩
  intro t l d
  obtain ⟨rfl,_,_,k⟩ := h.guarantee t l d
  exact ⟨v,(Nat.cast_le.mpr k).trans b⟩

end
end FastLDMI.Movement
