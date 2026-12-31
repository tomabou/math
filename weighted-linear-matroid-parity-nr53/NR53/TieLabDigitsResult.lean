import NR53.TieLabDigitsStep

/-! The last paid carry gives an optimal set in the original input. -/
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

variable (t : Phase.Trial F) (ed : Edition F δ)

theorem correct (i : Active F) :
    i.val.correct (answer ed i) := by
  apply setup_correct
  obtain ⟨z,h⟩ := (holds ed i (count i) le_rfl).1.solved
  refine ⟨z,?_⟩
  change BestBasis (setup i.val).matrix (workCost (frame i (count i)).weight z)
    ((setup i.val).decode (answer ed i)) at h
  rwa [frame_last] at h

end NR53.Branched.Rescan.Outer
