import NR53.TieLabDigitSizes

/-! Install the ordinary unmarked opening in the combined state. -/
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

def board (t : Phase.Trial F) : Board F :=
  let y := Rounds.init t.task
  ((Phase.noMark,y.2.1),y.1,y.2.2)

theorem unmarked (n : ℕ) : chosen n Phase.noMark = ∅ := by
  ext i
  simp [chosen_iff,Phase.noMark]

theorem initial :
    view t.task (board t) = Rounds.view t.task (Rounds.init t.task) := by
  unfold view board
  simp only [unmarked]
  rfl

theorem initial_ready :
    Snapshot.Ready t.task.1.matrix (weights t) (view t.task (board t)) := by
  rw [initial]
  exact (Rounds.initial t.starts).ready

theorem initial_oriented :
    Restart.Oriented (view t.task (board t)).chosen (board t).2.2.1.2.2 (board t).2.2.1.2.1 :=
  Restart.initial t.starts

end NR53.Branched.Rescan.Outer
