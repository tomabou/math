import FastLDMI.Audit.MassHigh.Driver

/-! # The actual algorithm passes the same store through the threshold test -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Global Global.Finder Global.Cache.SizePlan Global.Spiral
open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 2400
variable {K : Type} [Field K] [DecidableEq K] {m i N u : ℕ} {data : Label m i}
    {ε : ℝ} {z : Blueprint ε} {s : Tied.Source K} {active : Bool}

theorem high (s : Spiral.System) (r : Spiral.Prior (Spiral.fees s.bounds s.threshold) K N)
    (h : Geometry m i N u data) :
    High (s.plan.equipment s.threshold h (Spiral.source s.plan.q s.positive r)).upper
      (Fin m) data N (largeLimit N) := by
  apply stage (P:=stamp s.threshold N m i data.M)
    (g:=s.plan.dispatch h (Spiral.source s.plan.q s.positive r))
  rw [stamp_val,ready_eq]
  by_cases e : s.threshold < N
  · rw [decide_eq_true e]
    exact dispatched s.bounds h (fun _ => earlier s.plan.q s.positive
      (enough_bottom s.bounds s.threshold) (s.sufficient N e) r)
  rw [decide_eq_false e]
  exact dispatched s.bounds h (j:=0) (fun i => by contradiction)

/-- The recursion itself chooses this equipment, with no additional
assumption on an application-provided implementation. -/
theorem high_kit (s : Spiral.System) (h : Geometry m i N u data) :
    High (s.program.equipment K m i N u data h).upper
      (Fin m) data N (largeLimit N) := by
  change High (Spiral.build s.bounds s.positive s.sufficient K N m i u data h).1.upper _ _ _ _
  rw [Spiral.build,Nat.strongRecOn_eq]
  exact high s (fun n _ => Spiral.build s.bounds s.positive s.sufficient K n) h

end
end FastLDMI.Audit.Mass
