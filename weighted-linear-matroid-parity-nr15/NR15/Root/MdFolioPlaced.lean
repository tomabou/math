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
variable {h k i : ℕ} {u : Grove} {s : Script} {v : Call F}

open NR53.Contacts.Remap.Runs
variable {n : ℕ} {y : Grid F}

theorem new_address (b : k < s.cuts.1) (z : Masks.Correct s.1) :
    ((s.unpack y).2.1.2 (tip s.cuts k)).1 = (news (s.task y) k).1 ∧
    ((s.unpack y).2.1.2 (tip s.cuts k)).2.2.2.2 = masks s.1 (tip s.cuts k) := by
  have c := z.blocks
  have a := Script.locate_index (n:=s.count) (o:=tip s.cuts k) c b
    (c.lower b) (Nat.lt_of_succ_le (c.next b).le)
  have h : (Delayed.written (s.task y)).1 k = news (s.task y) k :=
    ((Delayed.success (s.task y)).1 k b).1
  rw [Script.unpack,ite_eq_right (show ¬decide (s.cuts.1 = 0) = true by simp;omega)]
  change ((tab _ s.count (s.savedFlag (Delayed.written (s.task y))) (tip s.cuts k)).1 =
      (news (s.task y) k).1) ∧ _
  simp only [Script.restore,tab_in _ _ (c.room b),Script.savedFlag,Compressed.pin,Script.plan,a,h,and_self]

theorem placed_tip (b : k < s.cuts.1) (z : Masks.Correct s.1)
    (v : Pack.Checked n (s.unpack y)) :
    (news (s.task y) k).1 < n ∧ masks s.1 (tip s.cuts k) (news (s.task y) k).1 = true := by
  have room : tip s.cuts k < (s.unpack y).1 := by
    rw [Script.unpack,ite_eq_right (show ¬decide (s.cuts.1 = 0) = true by simp;omega)]
    exact z.blocks.room b
  obtain ⟨j,p,q⟩ := v.unit room
  have a : ((s.unpack y).2.1.2 (tip s.cuts k)).2.2.2.2 j.val = true := by
    by_contra h
    exact one_ne_zero (q.symm.trans (v.small room j h))
  obtain ⟨r,m⟩ := new_address (y:=y) b z
  rw [← r,p,← m]
  exact ⟨j.isLt,a⟩

end NR15.Root.Cargo.Reopen
