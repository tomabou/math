import NR53.SkipClock
import NR53.BranchedSend

/-! Construction and readout of a guarded traversal. Both restore the original output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Events

/-! Charge a complete table of displacements by actual event count. -/
section
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}

def trial (z : Job F) (M : ℕ) := trials (supply z M) z.1.1.1 M

end

end NR53.Branched.Events
