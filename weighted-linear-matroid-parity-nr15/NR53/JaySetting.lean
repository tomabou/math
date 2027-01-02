import NR53.JayFile
import NR53.SilentBridgeRing

/-! Make the actual order of a child list part of the compact controller input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Skew Skew.Hubs Wedge
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {β : ℕ} {Y : Mem Bool} {L : Set (Fin n)}

namespace Docket
open Reserve.Splice OrderTree
def settingsAt (files : w.Docket) (β J : ℕ) (G : Log.Book) (v : Badge) (base : Mem ℕ) :
    Splice.Settings F := (printer x n β J G,files.bins,v,base)
end Docket

end NR53.Front.Look
