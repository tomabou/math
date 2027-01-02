import NR53.RampStart

/-! The data-dependent cap of the first price motion is the common increment in a genuine numerical prefix. This also bounds the clock used by the stored recovery. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Launch
open Finset Phase Snapshot Ordinary
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
variable {x : Task F} {c : Fin x.1.pairs → ℤ}

def job (x : Task F) := moveJob x.1 (prepare x)

end NR53.Launch
