import NR15.Root.MdFolioDeposit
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
variable {h k i : ℕ} {s : Script}


variable {j q len J : ℕ} {j₀ q₀ len₀ J₀ : ι → ℕ}
open NR15.Flag.Panel


structure Fare (δ : ℝ) (n N H a M j q d r J m : ℕ) (fee : ℝ) : Prop where
  books : Pivot.budget δ N H M ≤ fee
  dues : Rank.archivePrice δ N H M ≤ fee
  amount : Returning.Bill δ N H M j ≤ fee
  forward : ((n+1:ℕ):ℝ)*(H*H:ℕ)*((j:ℝ)+1) ≤ fee
  second : Tidy.bill δ N H M q ≤ fee
  coldFee : Thin.Ready.Price δ N H a M d ≤ fee
  wideFee : Thin.Ready.Price δ N H a M (d+2*r) ≤ fee
  rank : Rank.price δ (4096*N) (64*H) (8*M) (d+2*r) ≤ fee
  panel : NR15.Flag.Panel.Limits (64*H) (d+2*r) J
  pivotBill : NR15.Flag.Panel.fee δ (64*H) J (4096*N) ≤ fee
  readyBill : Tilt.idleFee δ N H m ≤ fee
  postBill : Tidy.bill δ N H m q ≤ fee


namespace Fare
variable {n N H a M r m w d k₀ : ℕ}
  (v : Fare δ n N H a M j q d r J m t)
include v

theorem paidArea (b : w ≤ 128*N) (c : k₀ ≤ 8192*(H*H)) :
    Pack.area k₀ w ≤ t :=
  (Rank.little δ M c b).trans v.dues

theorem room (b : w ≤ 128*N) (c : k₀ ≤ 8192*(H*H)) : Match.Room w k₀ t := by
  obtain ⟨p,y,r⟩ := Pack.area_le _ _ (v.paidArea b c)
  exact ⟨y,p,r⟩

theorem budget : 1 ≤ t := (Pack.area_budget ..).trans
  (v.paidArea (Nat.zero_le _) (Nat.zero_le _))

theorem width (b : w ≤ 128*N) : (w:ℝ) ≤ t :=
  Rank.tiny δ M H b |>.trans v.dues

theorem trim (b : w ≤ 128*N) (c : k₀ ≤ 8192*(H*H)) :
    (k₀:ℝ)*((w:ℝ)+1) ≤ t := by
  refine le_trans ?_ (v.paidArea b c)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem first : Slice.price δ N H M ≤ t := (le_max_left _ _).trans v.books

end Fare

end NR15.Root.Cargo.Reopen
