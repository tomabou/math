import FastLDMI.AxisInventory.Inspect
import FastLDMI.Audit.Field.Boundary

/-! Full static coverage for each of the programs run by the reduction. -/

namespace FastLDMI.AxisInventory
open LDMI Audit.FieldCheck

variable {K W A B I J : Type} {o : Ops K W} {f : A → B} {D : Dimensions}

open FastLDMI.Reduction
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 9000000
set_option maxRecDepth 4000

variable (K : Type) [Field K] [DecidableEq K] (n x y : ℕ)

theorem finishReady : Ready ⟨n,x,y⟩ (Physical.shape K n x y).finish.code := by
  run_tac inventory

theorem prepareReady : Ready ⟨n,x,y⟩ (Physical.shape K n x y).prepare.code := by
  run_tac inventory

theorem backReady : Ready ⟨n,x,y⟩ (back K n x y) := by
  run_tac inventory

theorem frontReady : Ready ⟨n,x,y⟩ (front K n x y) := by
  run_tac inventory

end FastLDMI.AxisInventory
