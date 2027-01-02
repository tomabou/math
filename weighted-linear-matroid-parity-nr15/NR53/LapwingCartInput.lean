import NR53.LapwingCartRealized

/-! Read the two dimensions from the actual frame and pair them with the charged packet and mask. -/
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

def Job.request (j : Job a e) (solver : Code F (Blocks.Task F) IDs) :=
  (((coldCart (j.cart solver)).physical,a.1.x.1.rows,a.1.x.1.pairs),j.corrected solver)

theorem request_pc (t : MiddleRun.Kit F δ E k)
    {v : I → Visit F} (jobs : ∀ i, Job (v i) t.machine) :
    Paced F (returnsFrom v) (fun i => (jobs i).request t.solver)
      (fun i => (jobs i).B + due δ (v i)) (route v) := by
  have f := Job.supply jobs t.cover t.reader.pos t.reader.small
  have w := Paced.input (F:=F) (a:=returnsFrom v)
    (T:=fun i => (jobs i).B + due δ (v i)) (Q:=route v)
  exact ((physical_pc t jobs).pair w.fst.fst.fst.fst.fst).pair f.snd.snd.snd.snd

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
