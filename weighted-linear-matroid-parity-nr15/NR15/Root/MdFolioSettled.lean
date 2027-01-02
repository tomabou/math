import NR15.Root.MdFolioFunds
import NR15.Root.MdFolioDimension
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


variable {n N H b M r m w l k₀ : ℕ}

theorem Fare.allowance (f : Fare δ n N H b M j q l r J m t) (a : n ≤ N)
    (p : k₀ ≤ H*H) : Ledger.allowance n k₀ ≤ t := by
  apply le_trans _ (f.paidArea (show 2*n ≤ 128*N by omega)
    (show 2*k₀ ≤ 8192*(H*H) by omega))
  unfold Pack.area Ledger.allowance
  push_cast
  rw [mul_comm (2*(n:ℝ)+1)]

theorem Recovering.ship (y : Recovering x j q (l+2*r) δ t)
    (f : Fare δ x.wide x.total x.high x.low x.side j q l r J m t)
    (e : x.count = l+2*r) (small : l+2*r ≤ 128*(x.high*x.high))
    (ink : x.ask.1.1 = Ledger.span x.wide ∧
      (enumerate x.ask.1.2.1 x.ask.1.1).1 ≤ x.high*x.high)
    (sz : x.updated.1 = x.wide)
    (rows : x.visibleRows ≤ x.high*x.high) :
    Shipping x j q (l+2*r) J δ t := by
  obtain ⟨nz,s⟩ := y.indexed
  have h := s.space
  have n := NeZero.pos x.wide
  have ch : x.count ≤ 128*(x.high*x.high) := e.le.trans small
  have v : x.updated.1 ≤ 128*x.total := by omega
  have w : x.visibleRows ≤ 8192*(x.high*x.high) := by omega
  obtain ⟨_,z,p⟩ := f.room v w
  refine ⟨y,?_,tall ink.1 ink.2 ch,?_,?_,(heightBound x.ask).1,?_,f.pivotBill,
    ?_,sz,z,p⟩
  · rw [readingCount ink.1,e]
    exact f.panel
  · rw [show 64*x.high*(64*x.high) = 4096*(x.high*x.high) by ring]
    omega
  · rw [ink.1];unfold Ledger.span;omega
  · rw [ink.1];unfold Ledger.span;omega
  rw [trim_eq]
  exact f.trim v w

end NR15.Root.Cargo.Reopen
