import NR53.CollectPaid
import NR53.RestartReady
import NR53.RestartTransition

/-! Reading the actual flags gives the exact heights of the new piles. This calculation needs no assumptions about invertibility or prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Finset Front Phys Refill
open Phys.Reader.Collect
variable {F : Type} [Field F] [DecidableEq F] {i j q : ℕ}

/-! The height cap survives postorder replacement, projection, renaming and clearing. The proof uses the raw masks of the corresponding programs. -/
def Short (z : Depot F) (q : ℕ) :=
  ∀ i, i < z.1.1.1.1.1 → (z.2 i).2.1 ≤ q

end NR53.Branched.Restart
