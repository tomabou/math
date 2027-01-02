import NR53.BindPages
import NR53.InspectSpread

/-! Couple the directory update with the root search. The first projection is the original search on exactly the same packet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
open Front
abbrev JourneyData (F : Type) := Packet F × Ledger F

namespace JourneyData
variable (x : JourneyData F)

def present (y : Drive F) (l : Ledger F) :=
  tab false y.1.1.1.1 (fun i => (l.2.1 i).head.1)

def compose (y : Drive F) (l : Ledger F) : Bind F :=
  (Survey.counts (y.1.1.1,y.1.1.2.1,(later y).1.1.2.1,present y l),
    l,(travel y).1,y.1.2,(litData y).2.2.1)

end JourneyData

end NR53.Packing
