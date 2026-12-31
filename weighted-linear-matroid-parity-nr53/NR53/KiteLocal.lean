import NR53.InitLabPeriodLocalTime
import NR53.RecoveryRegion

/-! Discharge the local-time premise of the cut program with the estimate for the actual region under the branch. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Recovery

theorem subtreeEstimate {δ : ℝ} (e : 0 < δ) : SubtreeEstimate δ :=
  fun z n => z.subtree e n

end NR53.Branched.Rescan.Period
