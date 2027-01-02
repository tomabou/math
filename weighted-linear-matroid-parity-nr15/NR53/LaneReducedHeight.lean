import NR53.LaneRateSummary
import NR53.Contract

/-! The two-dimensional algorithm after exterior-square reduction. The extra factor of two comes from paired columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Represent
open Finset Elim Branched
variable {F : Type} [Field F] [DecidableEq F] {ε δ : ℝ}
  {k : ℕ} {d : Reader F} {i : Active F} {I : Type*}
open Branched.SweepDigits

theorem extra_log (ε : ℝ) (i : Active F) (n : ℕ) :
    Phase.total ε (n+1) i = Phase.total ε n i * logFactor (Phase.size i) := by
  unfold Phase.total Phase.allowance
  rw [pow_succ]
  ring

end NR53.Represent
