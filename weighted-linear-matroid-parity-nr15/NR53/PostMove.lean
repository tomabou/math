import NR53.FromPost

/-! From the preceding weak certificate through both maximum
ties on either side of the first actual price move. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Launch
open Finset Phase Snapshot Ordinary
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
variable {x : Task F} {c : Fin x.1.pairs → ℤ}

abbrev Passage (F : Type) := PreparedData F × TreeData

def board (a : Input F) (q : Passage F) : Ordinary.State F := (a,q.1.1)

namespace Starts
variable (h : Starts x c)
include h

end Starts
end NR53.Launch
