import FastLDMI.Gate.Equipment

/-! # Existence of a complete run supported on finite searches -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Gate
open Global Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2700
set_option maxRecDepth 4600
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Global.Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}

/-- This auxiliary existence proof has no role in choosing the exponent
of the main bound. We only need one terminating run to extract the
domain evidence. -/
theorem termination (p : Spiral.System)
    {z : K → Bool} (test : ZeroOracle z) {J : IntegerInput n x y K} (h : IsSkew J) :
    ∃ s t, (protectedProgram p).Physical test J s t := by
  let c := 2 * (p.exponent + exponent p.degree)
  have gap : c < max 0 c + 1 := lt_add_of_le_of_pos (le_max_right ..) zero_lt_one
  have pos : 0 < max 0 c + 1 := lt_add_of_le_of_pos (le_max_left ..) zero_lt_one
  have e := p.plan.q.physicalOptimize p.positive (kit_ok p)
    (grows (paid_cost p.bounds) (multiplier p.bounds p.threshold)) gap pos
  obtain ⟨_,_,u⟩ := e
  obtain ⟨⟨s,t⟩,v,_⟩ := (u K z test n x y J h).1
  exact ⟨s,t,(Concrete.physical_eq _ test J s t).mpr v⟩

end
end FastLDMI.Gate
