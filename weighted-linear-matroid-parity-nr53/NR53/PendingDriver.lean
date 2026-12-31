import NR53.PendingEpoch
import NR53.Amortized

/-! An adaptive client is itself a finite program. It chooses a request from its private state, the iteration number and the previous scalar answer. The reference trajectory uses the direct table operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows.Pending
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j l s w c : ℕ} {δ : ℝ} {u v : Mem Bool} {x y : Mem F}
variable {S : Type}

abbrev Driver (F S : Type) := Code F (ℕ × S × F) (S × Action F)
abbrev Session (F S : Type) := ((ℕ × ℕ) × ℕ × ℕ) × S × Grid F

variable {D : Driver F S} {x : Session F S}

end NR53.Windows.Pending
