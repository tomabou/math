import NR53.TerminalEquiv
import NR53.FleetSide
import NR53.OrientNew
import NR53.RoundsBounds

/-! The file is made from the actual stacks of the terminating dictionary. Numbering of the legs is recovered from the two address arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Terminal
open Matrix Finset Skew Phys Front Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K : Selection p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {v : Addr} {x : Tableau F} {z : Depot F} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F}

def name (v : Addr) (i : ℕ) (b : Bool) :=
  if b then v.2.1 (v.1 i) else v.1 i

end NR53.Branched.Terminal
