import NR53.TieLabOutputClose
import NR53.TieLabDigitsLoop
import NR53.TieLabDigitsKit

/-! Run the terminal publication on the paid digit algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable {ε : ℝ}

theorem published (ed : Edition F δ) (p : δ ≤ ε) : Flow.ExplicitGoal F ε :=
  Flow.publish_close (ed.e.pos.trans_le p) (exponent ed)
    (paid_active ed p) (correct ed)

theorem solver_printed (z : Solver F δ) (h : 0 < δ) (k : δ ≤ 1/2)
    (p : δ ≤ ε) : Flow.ExplicitGoal F ε := by
  obtain ⟨e⟩ := search_kit F h k
  exact published (edition e z) p

end NR53.Branched.Rescan.Outer
