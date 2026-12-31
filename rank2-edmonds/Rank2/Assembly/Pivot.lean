import Rank2.Assembly.Batch
import Rank2.PivotLocal.Stage

/-! The rank computation and the recovery bound follow from one
local improvement and the two rank-gap schedules. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

theorem from_improve {ε : ℝ} (hε : 0 < ε)
    (step : ∀ δ : ℝ, 0 < δ → Local.Improve.Speed δ)
    (middle : Stage.Middle (ε/2)) (warm : ∀ δ : ℝ, 0 < δ → Stage.Warm δ) : Target ε :=
  from_local hε (pivotLocal (half_pos hε) step) middle warm

end Rank2

