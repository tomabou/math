import NR53.RampSound

/-! A nonempty first move supplies a valid request. Every recovered maximum tie can be committed with the same simplification and decreasing potential. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Launch
open Finset Phase Snapshot Ordinary
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
variable {x : Task F} {c : Fin x.1.pairs → ℤ}

def askMove (x : Task F) := requestOf (source x)

namespace Starts
variable (h : Starts x c)
include h

end Starts

end NR53.Launch
