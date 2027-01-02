import NR53.PresetTest
import NR53.OrdinaryComplete

/-! Shortest augmentation via the price process. Give a flip of
either sign cost two and give each consumed single price d. The
two-single feasibility threshold is then the actual shortest length. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Len
section
open Finset Ordinary
open scoped symmDiff
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {d : ℕ}

theorem width (a : Completed A J S) (b : Completed A K T) : distance J K ≤ r := by
  have := distance_card J K
  have := a.2
  have := b.2
  omega

end

end NR53.Len
