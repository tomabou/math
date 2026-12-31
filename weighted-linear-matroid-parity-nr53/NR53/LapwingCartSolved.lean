import NR53.LapwingCartRestore
import NR53.InitLabPeriodKinQuietRun
import NR53.WideLabParcelPaid

/-! Reassemble every charged period and use the two branches of the decision to solve the middle regime. -/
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

theorem printed_pc (t : MiddleRun.Kit F δ E k)
    {v : I → Visit F} (jobs : ∀ i, Job (v i) t.machine) :
    Paced F (fun i => (jobs i).request t.solver) (fun i => (jobs i).printed t.solver)
      (fun i => (jobs i).B + due δ (v i)) (route v) := by
  have s (i) := (Job.boxed t (jobs i)).1
  have h := Ledger.Masks.RestoreRun.paid s t.reader.pos t.reader.small
    (fun i => (v i).1.x.1.rows) (fun i => (v i).1.x.1.pairs)
    (fun i => (jobs i).corrected t.solver)
  exact (h.paced (route v)).mono (fun i => (restoration_price ..).trans (jobs i).rate)

/-- Complete a period using the numerical report of its final search. -/
theorem solve_period (t : MiddleRun.Kit F δ E k) : Premise F δ E false := by
  intro J v quiet
  obtain ⟨jobs,term⟩ := run t.machine t.width t.reader.pos t.reader.small v quiet
  exact settle t v jobs term (printed_pc t jobs)

/-- Both outcomes of the initial test are implemented by uniform costed programs. -/
theorem solved (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (p : 0 < δ)
    (d : δ ≤ 1/2) : Nonempty (Outer.Solver F δ) :=
  provide p d solve_period

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
