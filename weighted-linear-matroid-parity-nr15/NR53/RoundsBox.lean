import NR53.RoundsBounds

/-! One common cost rectangle from the digit boundary dominates every dictionary consumed along the trace. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F} {j : ℕ} {t : Trial F}

theorem box {s : State F} {t : Trial F} {j : ℕ}
    (v : Stage t.task (Phase.charges t.j t.a) s j) :
    Branched.work (data t.task s) ≤ 4*t.unitArea := by
  let b := Forest.spanTree (Launch.job t.task).1
  have h := v.height
  have w := v.span
  refine le_trans (b:=Forest.unitWork (Launch.job t.task)) ?_ t.work_le
  change (b:ℝ)*b + t.task.1.pairs + (((width s:ℝ)+1)*((rows s:ℝ)+1) +
    ((width s:ℝ)+1)*((t.task.1.rows:ℝ)+1)) ≤
    (b:ℝ)*b + t.task.1.pairs + (((width (init t.task):ℝ)+1)*((rows (init t.task):ℝ)+1) +
    ((width (init t.task):ℝ)+1)*((t.task.1.rows:ℝ)+1))
  gcongr

end NR53.Branched.Rounds
