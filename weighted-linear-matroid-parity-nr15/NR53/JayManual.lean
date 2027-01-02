import NR53.JaySetting
import NR53.SilentRankFee

/-! The same list order is used by the normal branch, the opening branch and the final traversal. -/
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
def manualAt (files : w.Docket) (β J : ℕ) (G : Log.Book) (base : Mem ℕ) : Manual F :=
  (((J,G),shiftSource x n β),files.bins,base)
end Docket

end NR53.Front.Look
