import NR15.Root.MdFolioUnpack
import NR15.Root.MdFast
import NR53.WideLabUpperPrunePay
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


variable {j q len J : ℕ} {j₀ q₀ len₀ J₀ : ι → ℕ}
open NR15.Flag.Panel


def receipt (x : Reopen F) : LiftIn F := (x.file.desk,Flip.run x.ask)
def visibleRows (x : Reopen F) := (enumerate x.updated.2.1 x.updated.1).1

structure Shipping (x : Reopen F) (j q len J : ℕ) (δ t : ℝ) : Prop
    extends Recovering x j q len δ t where
  load : Limits (64*x.high) (Flip.build x.ask).2.1.1 J
  tall : Flip.height (Flip.build x.ask) ≤ (64*x.high)*(64*x.high)
  capacity : (64*x.high)*(64*x.high) ≤ 4096*x.total
  goal : x.ask.1.1 ≤ 4096*x.total
  fits : Flip.height (Flip.build x.ask) ≤ x.ask.1.1
  nonempty : 0 < x.ask.1.1
  pivotBill : NR15.Flag.Panel.fee δ (64*x.high) J (4096*x.total) ≤ t
  trim : Ledger.trimCost x.receipt ≤ t
  updatedWidth : x.updated.1 = x.wide
  rows : (x.visibleRows:ℝ) ≤ t
  area : (x.visibleRows:ℝ)*x.updated.1 ≤ t

variable (a : ι → Reopen F) (d : 0 < δ)
    (u : ∀ i, Shipping (a i) (j₀ i) (q₀ i) (len₀ i) (J₀ i) δ (T i))
include d u


theorem paid_receipt : Paid F a (fun i => (a i).receipt) T := by
  have b : Budget T := fun i => (u i).budget
  have p := paid_order a d (fun i => (u i).toReadings)
  have f : Fixed F (fun x : Reopen F => (64*x.high,4096*x.total)) := by circuit
  have y := Flat.paid (N:=fun i => 4096*(a i).total) d _ (fun i => (u i).load)
    (fun i => (u i).tall) (fun i => (u i).capacity)
    (fun i => (u i).goal) (fun i => (u i).fits) (fun i => (u i).nonempty)
  exact (paid_file a (fun i => (u i).toPrologue)).fst.snd.pair
    ((p.pair (f.paid a b)).seq (y.mono (fun i => (u i).pivotBill)))

theorem paid_updated : Paid F a (fun i => (a i).updated) T := by
  have w (i) : ((a i).updated.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (u i).updatedWidth.le).trans (u i).width
  exact (paid_receipt a d u).seq (Ledger.paid_trimmed _ (fun i => (u i).budget) w
    (fun i => (u i).trim))

theorem paid_target : Paid F a (fun i => (a i).target) T := by
  have b : Budget T := fun i => (u i).budget
  have n : Fixed F (fun x : Reopen F => x.wide) := by circuit
  have z : Fixed F (fun x : Reopen F × ℕ =>
    if x.1.live.1.cut x.2 then x.1.held.1.owner x.2 else x.1.live.1.owner x.2) := by circuit
  have w := n.payTab (.num 0) z a b (fun i => (u i).width)
  have y : Fixed F (fun x : Reopen F => (x.held.1.cut,x.chosen)) := by circuit
  exact (n.paid a b).pair (w.pair (y.paid a b))

theorem paid_pruned (h : Bool) :
    Paid F a (fun i => prune (a i).target (a i).updated h) T := by
  have w (i) : ((a i).updated.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (u i).updatedWidth.le).trans (u i).width
  exact ((paid_target a d u).pair (paid_updated a d u)).seq
    (UpperFile.paid_prune h _ (fun i => (u i).budget) w (fun i => (u i).rows)
      (fun i => (u i).area))

theorem paid_shelf : Paid F a (fun i => (a i).shelf) T := by
  have b : Budget T := fun i => (u i).budget
  have r := (paid_target a d u).seq (Refill.Repoint.paid _ b (fun i => (u i).width))
  have w := (paid_script a d (fun i => (u i).toRecovering)).fst
  have f : Fixed F (fun x : Script => x.prices) := by circuit
  exact (((paid_pruned a d u false).pair (w.thenFixed f b)).pair
    (paid_unpack a d (fun i => (u i).toRecovering))).pair
    (r.pair (paid_target a d u).snd.snd.fst)

end NR15.Root.Cargo.Reopen
