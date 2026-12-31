import NR53.StackRead
import NR53.ClockCost
import NR53.IndexStep
import NR53.PaidWhile

/-! Stop exploring as soon as the remaining time reaches zero. The state and the exact number of charged events are defined on one trajectory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Skip
open Matrix Finset Skew Skew.Hubs
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Cabinet F} {r : X → Cabinet F} {f : X → X}

def visits (x : Cabinet F) : ℕ → ℕ
  | 0 => 0
  | j+1 => if leftTime x = 0 then 0 else visits (tick x) j + 1

theorem visits_le (x : Cabinet F) (j : ℕ) : visits x j ≤ j := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [visits]
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih _)

end NR53.Front.Skip
