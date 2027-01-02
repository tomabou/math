import NR53.RoundsData
import NR53.ArchiveFee
import NR53.PrefixRounds
import NR53.RoundsOpen
import NR53.ExactExit
import NR53.RoundsExact
import NR53.FirstArea

/-! The cap of a digit trial is at most three times its row scale. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
open Phase.Trial
variable {t : Trial F}

theorem cap_bound (t : Trial F) : cap t.task ≤ 3*t.m := by
  have h : t.task.2.1+1 ≤ 2*t.m := t.initial_size.2
  change t.m+t.task.2.1+1 ≤ _
  omega

end NR53.Branched.Rounds
