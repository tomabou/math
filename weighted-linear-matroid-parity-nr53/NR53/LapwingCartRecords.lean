import NR53.LapwingCartBoxed

/-! Read the exact mask and assign the verified cost parameters to the active rows and cuts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun.Quiet
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew Ledger.Restore
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {δ : ℝ} {E k : ℕ} {a : Visit F} {e : Stock.Engine F k δ}
  {D : Selection a.1.x.1.pairs} {l : Ordinary.Answer} {B : Ledger.Restore.Input F}
open Ledger.Restore.Pricing
variable {j : Job a e}

open Ledger.Masks
variable {solver : Code F (Blocks.Task F) IDs}

set_option maxHeartbeats 650000 in
theorem realized (t : MiddleRun.Kit F δ E k) (j : Job a t.machine) : Realized t j := by
  obtain ⟨sz,g⟩ := Job.boxed t j
  unfold Ledger.Completed at g
  change Granted _ _ _ (j.solution t.solver) _ (j.y.after t.machine) (j.corrected t.solver)
    ((coldCart (j.cart t.solver)).present a.1.x.1.rows a.1.x.1.pairs (j.corrected t.solver)) _ _ at g
  rw [cold_present] at g
  exact ⟨g,rfl,sz.report.1,sz.report.2.2⟩

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
