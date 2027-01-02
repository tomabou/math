import NR15.Tier.LbSpace
import NR15.Tier.LcReceipt
import NR15.Tier.SrRun
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open NR53 NR15 NR15.Ruler Finset Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {solver : Sparse.Input F → Sparse.Stage F}
set_option maxHeartbeats 800000
open Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Postorder Postorder.Split Contacts.Remap Observed
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}


structure Capacity (solver : Sparse.Input F → Sparse.Stage F) (u : Cursor F) : Prop where
  x : Ruler.charge u.input.file u.input.spans ≤ 100*u.base
  y : Ruler.charge (u.stage solver).1.1.1 (u.stage solver).1.1.2 ≤ 100*u.base
  rows : u.input.file.rows ≤ u.input.file.width
  matchWidth : u.input.file.width = (u.stage solver).1.1.1.width

theorem capacity (iss : Issuer F) (g : HotSolves solver) (h : u.Active) :
    Capacity solver u := by
  have z := (h.1.hot_trace h.2 iss g).2
  have p : Sparse.Extent u.cols u.height (u.input.file,u.input.spans) := by
    obtain ⟨_,_,_,s,_⟩ := g
    exact (h.1.trace h.2 iss s).1.shape
  have q : Sparse.Extent u.cols u.height ((u.stage solver).1.1.1,(u.stage solver).1.1.2) :=
    ⟨z.width,z.count,z.blocks⟩
  have b : (u.height:ℝ)*u.cols ≤ u.base := Data.slot_display (Data.live.mp h.2).2
  obtain ⟨_,d,_⟩ := Restart.sorted u.mark u.1.lit u.width
  exact ⟨charge_extent p u.cols_base u.height_base b u.base_pos,
    charge_extent q u.cols_base u.height_base b u.base_pos,d.bound,z.width.symm⟩

theorem fits_issueLog (iss : Issuer F) (g : HotSolves solver)
    (h : Ready u.1) (k : u.2 < u.1.size) :
    Log.FitsBudget (issueLog solver u.1 u.2) (100*u.base) := by
  have e : Log.FitsBudget (zeroLog F) (100*u.base) := by
    have : 0 ≤ 100*u.base := by linarith [u.base_pos]
    simpa [Log.FitsBudget,zeroLog,Log.blank,Log.empty] using this
  unfold issueLog
  split_ifs with a b
  · exact e
  · have d := capacity (u:=u) iss g ⟨h,Data.live.mpr ⟨k,a⟩⟩
    exact fit_issue d.x d.y d.rows d.matchWidth
  exact e

end NR53.Repair.Actual.Forest.Review
