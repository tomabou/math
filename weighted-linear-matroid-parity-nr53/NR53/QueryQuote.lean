import NR53.PulseBudget
import NR53.EchoCache
import NR53.PulseLevel
import NR53.SplitCost
import NR53.EventsPort
import NR53.SplitCosted
import NR53.EventsExtreme
import NR53.QueryPath

/-! One search transcript for ordinary widths, including the final numeric measurement and the committed motion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Events
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}

def answer (z : Job F) := (extent z,measure z (extent z))
def commit (y : Job F) := start (prepare y) (extent y)

end NR53.Branched.Events
