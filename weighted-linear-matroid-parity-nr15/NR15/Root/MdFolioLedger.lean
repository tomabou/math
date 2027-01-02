import NR15.Root.MdFolioScope
import NR15.Root.MdFolioReading
import NR53.WideLabShortCollect
import NR53.WideLabPostGuide
import NR15.Root.MdFolioRaw
import NR15.Root.MdFileDues
import NR15.Roll.Done
import NR15.Root.MdTrial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section
namespace NR15.Root.Cargo.Reopen
open NR53 NR53.Nested NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open NR53.Repair.Actual.Middle.Veil.Prefixes
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {t : ℝ} {x : Reopen F}

open NR53.Replace NR53.Replace.Partial NR53.Replace.Adaptive
open NR53.Branched.Reduce NR53.Wedge.Spin.Deferred.Ledger.Pack
open NR53.Postorder.Split.Pages
open NR53.Contacts.Remap.Runs
variable {h k i : ℕ} {s : Script} {v : Call F}



variable {j q len : ℕ} {j₀ q₀ len₀ : ι → ℕ}


def economical (x : Reopen F) := 2*((8*x.side)*(8*x.side)) ≤ 64*x.high

structure Recovering (x : Reopen F) (j q len : ℕ) (δ t : ℝ) : Prop
    extends Readings x j q len δ t where
  positive : 0 < x.plan.width
  equal : x.plan.width = x.wide
  correct : Masks.Correct x.plan.1
  checked : Pack.Checked x.wide (x.plan.unpack x.answer)
  masks : x.plan.1.rankBill ≤ t
  cells : x.plan.usage ≤ t
  toll : ¬ economical x → WideChoice.tariff (9/4+δ) x.plan.cuts.1
    (x.plan.cuts.1+x.plan.width) ≤ t
  effort : NR53.Replace.Partial.effort x.clump (64*x.high) ≤ t

variable (a : ι → Reopen F) (d : 0 < δ)
    (u : ∀ i, Recovering (a i) (j₀ i) (q₀ i) (len₀ i) δ (T i))
include d u


theorem paid_script : Paid F a (fun i => ((a i).plan,(a i).answer)) T := by
  have p := paid_brief a d (fun i => (u i).toPrologue)
  exact p.snd.fst.pair (paid_answer a d (fun i => (u i).toReadings))

theorem paid_task : Paid F a (fun i => (a i).plan.task (a i).answer) T :=
  (paid_script a d u).seq ((Script.paid_task _ (fun i => (u i).correct)).mono
    (fun i => (u i).masks))

theorem paid_written (p : ∀ i, 0 < (a i).plan.cuts.1) :
    Paid F a (fun i => Delayed.written ((a i).plan.task (a i).answer)) T := by
  let test := fun i => decide (2*((8*(a i).side)*(8*(a i).side)) ≤ 64*(a i).high)
  have b : Budget T := fun i => (u i).budget
  have f : Fixed F (fun x : Reopen F => decide (2*((8*x.side)*(8*x.side)) ≤ 64*x.high)) := by
    circuit
  apply Paid.split (p:=test) b (f.paid a b)
  · let J := {i // test i = true}
    let z := fun i : J => a i.val
    have g (i : J) := (u i.val).toReadings.short (of_decide_eq_true i.property)
    have sc (i : J) := scope (u i.val).equal (u i.val).correct (u i.val).checked (g i)
    have y := paid_clump z d (fun i => (u i.val).toReadings)
    exact (y.pair (paid_task z d (fun i => u i.val))).seq
      ((NR53.Replace.Partial.paid_receipt _ _ _ sc (fun i => p i.val)
        (fun i => (u i.val).positive)).fst.mono (fun i => (u i.val).effort))
  · let J := {i // test i ≠ true}
    let z := fun i : J => a i.val
    exact (paid_task z d (fun i => u i.val)).seq
      ((Postorder.Job.paid_receipt (square_product F δ d) (by linarith)
        (fun i : J => (z i).plan.task (z i).answer)
        (fun i => p i.val) (fun i => (u i.val).positive)).fst.mono
      (fun i => (u i.val).toll (fun x => i.property (decide_eq_true x))))

end NR15.Root.Cargo.Reopen
