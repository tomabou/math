import NR53.LaneReload
import NR53.NeedleFile
import NR53.LaneStock
import NR53.SweepCommon
import NR53.SparsePressInvoice
import NR53.FleetSide
import NR53.OrientNew
import NR53.TerminalCompact
import NR53.HeightRate
import NR53.OrbitSlim
import NR53.StreamRateBuild
import NR53.TightRate
import NR53.DelayActive
import NR53.TightLimit
import NR53.DelayGoal
import NR53.LaneRunDigits

/-! Rescale both monomials separately. Their row powers are five thirds and one third before the arithmetic overhead. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.SweepDigits
open Finset Phase
variable {F : Type} [Field F] [DecidableEq F] {k : ℕ} {δ : ℝ} {d : Reader F}

/-! Include the reserve charged when interpreting installed readers and bound the digit count. -/

theorem lane_cap_scale (i : Active F) : 1+(laneCap i.val:ℝ) ≤ 22000021*logFactor (size i) := by
  rw [laneCap,dite_eq_left i.property]
  exact_mod_cast (by have := logFactor_pos (size i); omega :
    1 + 20*(1100001*logFactor (size i)) ≤ 22000021*logFactor (size i))

end NR53.Branched.SweepDigits
