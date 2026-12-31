import NR53.LapwingCartRecords

/-! Combine the retained directory, terminal clock and physical restoration for this execution. -/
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

variable (t : MiddleRun.Kit F δ E k) (v : I → Visit F)
  (jobs : ∀ i, Job (v i) t.machine)

def Job.printed (j : Job a e) (solver : Code F (Blocks.Task F) IDs) :=
  (j.corrected solver,(coldCart (j.cart solver)).present a.1.x.1.rows a.1.x.1.pairs
    (j.corrected solver))

theorem settle
    (d : Paced F (returnsFrom v) (fun i => (jobs i).y.terminal t.machine)
      (fun i => (jobs i).B + due δ (v i)) (route v))
    (g : Paced F (fun i => (jobs i).request t.solver)
      (fun i => (jobs i).printed t.solver)
      (fun i => (jobs i).B + due δ (v i)) (route v)) :
    Serve δ E v (returnsFrom v) := by
  have w := ((request_pc t jobs).seq g).snd
  exact completed t v jobs (fun i => (jobs i).raw t.solver)
    (fun i => pack_return t (jobs i) (realized t (jobs i))) d
    (w.congr (fun i => cold_present ((jobs i).cart t.solver)
      ((jobs i).corrected t.solver) (v i).1.x.1.rows (v i).1.x.1.pairs))

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
