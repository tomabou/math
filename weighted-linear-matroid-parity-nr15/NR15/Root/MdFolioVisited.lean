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
variable {h k i : ℕ} {u : Grove} {s : Script} {v : Call F}


def clump (x : Reopen F) := (x.secondCall.assay x.plan.1).batch

theorem short_low (v : Canvas.Short u h) : u.Low h := by
  intro i z
  simpa only [Grove.visits,Grove.area,mem_filter,mem_range,z,true_and,Canvas.visits]
    using v.bound i z

theorem clump_at (e : x.plan.width = x.wide) (b : k < x.plan.cuts.1) (i : ℕ) :
    i ∈ x.clump.area k ↔ i < x.wide ∧ masks x.plan.1 (tip x.plan.cuts k) i = true := by
  rw [Grove.area,mem_filter,mem_range]
  change i < x.wide ∧
    reused x.wide x.plan.width x.plan.cuts.1 (identities x.wide)
      (endings x.plan.cuts (masks x.plan.1)) k i = true ↔ _
  by_cases t : i < x.wide
  · rw [reused_in _ b t,identities_at t,e,endings,tab_in _ _ b]
    simp [t]
  simp [t]

theorem zero_at (b : k < s.cuts.1) (t : i < s.width)
    (m : masks s.1 (tip s.cuts k) i ≠ true) :
    (v.assay s.1).result k i = 0 := by
  let y := v.assay s.1
  have z : y.zone k i ≠ true := by
    change endings s.cuts (masks s.1) k i ≠ true
    rw [endings,tab_in _ _ b]
    exact m
  change y.result k i = 0
  rw [Assay.result,Assay.restrict,tab_in _ _ (show k < y.count from b),
    tab_in _ _ (show i < y.width from t),ite_eq_right z]

theorem cover_task (e : x.plan.width = x.wide) (b : k < x.clump.count) :
    Covers x.clump k (Delayed.data (x.plan.task x.answer) k) := by
  intro i y
  change k < x.plan.cuts.1 at b
  change rectangle x.plan.cuts.1 x.plan.width x.answer k i = 0
  by_cases hi : i < x.plan.width
  · rw [rectangle_in _ b hi]
    have z : masks x.plan.1 (tip x.plan.cuts k) i ≠ true :=
      fun p => y ((clump_at e b i).mpr ⟨hi.trans_eq e,p⟩)
    rw [Reopen.answer,invoke,mix,tab_in _ _ b]
    split <;> exact zero_at b hi z
  simp [rectangle,tab,b,hi]

end NR15.Root.Cargo.Reopen
