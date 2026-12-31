import NR53.TieLabWalkAnswer
import NR53.FirstRoom
import NR53.OrientNew
import NR53.ExactExit

/-! Select the twelfth-root ruler and a uniform input span. -/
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

variable (t : Phase.Trial F)
    (e : Guard.Kit F δ) (z : Solver F δ)

def root (t : Phase.Trial F) := Interval.scale (28*t.task.1.rows+5)
def span (t : Phase.Trial F) := 4*t.maxSpan
def weights (t : Phase.Trial F) := Phase.charges t.j t.a

theorem root_le : root t^12 ≤ 4*t.maxRow := by
  have j := Interval.size (show 0 < 28*t.task.1.rows+5 by omega)
  have := t.starts.pos
  unfold root Phase.Trial.maxRow
  omega

theorem root_ge : 28*t.task.1.rows+5 ≤ root t^12 := Interval.cap _

theorem span_eq : span t = 4*(40960*(t.task.1.rows+2*t.task.1.pairs)) := rfl

theorem span_enough : 165 ≤ span t := by
  have := t.starts.pos
  rw [span_eq]
  omega

theorem root_scope : Scope t.task (weights t) (root t) (span t) := by
  have l := root_le t
  have g := root_ge t
  have n : 4*t.maxRow ≤ span t := Nat.mul_le_mul_left _ t.room.2.2.2.2.2.2.1
  have v : t.task.2.1+1 ≤ 2*t.task.1.rows := t.initial_size.2
  have p := t.starts.pos
  have a := span_eq t
  constructor
  · exact t.starts
  all_goals omega

end NR53.Branched.Rescan.Outer
