import NR53.PrefixCost
import NR53.RefillCell

/-! Each new pile starts empty and subsequent writes charge and maintain all three running sums. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Finset Front
variable {F : Type} [Field F] [DecidableEq F] {i q : ℕ}

theorem sums_write (x : File F) (i q : ℕ) :
    Pile.Sums i (x.cell i q).2.2 := by
  induction q with
  | zero => exact Pile.Sums.empty rfl
  | succ q ih =>
    change Pile.Sums i (x.write i q (x.cell i q)).2.2
    rw [File.write]
    split
    · exact ih.add _ _ _ _
    exact ih

theorem sums_towers (x : File F) (l : i < x.width) : Pile.Sums i (x.towers i) := by
  rw [File.towers,tab_in _ _ l,File.line,tab_in _ _ l]
  exact sums_write x i _

end NR53.Branched.Refill
