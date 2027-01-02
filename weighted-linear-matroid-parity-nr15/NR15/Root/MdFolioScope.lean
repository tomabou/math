import NR15.Root.MdFolioPlaced
import NR15.Root.MdFolioVisited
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
variable {h k i : ℕ} {s : Script} {v : Call F}

open NR53.Contacts.Remap.Runs


theorem scope (e : x.plan.width = x.wide)
    (z : Masks.Correct x.plan.1) (v : Pack.Checked x.wide (x.plan.unpack x.answer))
    (u : Canvas.Short x.clump h) :
    Partial.Scoped x.clump (x.plan.task x.answer) h := by
  refine ⟨u.toSound,short_low u,rfl,e,fun k b => cover_task e b,?_⟩
  intro k b
  exact (clump_at e b _).mpr (placed_tip b z v)

variable {j q len : ℕ} {j₀ q₀ len₀ : ι → ℕ}

theorem Readings.short (u : Readings x j q len δ t)
    (b : 2 * ((8*x.side)*(8*x.side)) ≤ 64*x.high) :
    Canvas.Short x.clump (64*x.high) := u.counted.right.short b

variable (a : ι → Reopen F) (d : 0 < δ)
    (u : ∀ i, Readings (a i) (j₀ i) (q₀ i) (len₀ i) δ (T i))
include d u

theorem paid_clump : Paid F a (fun i => (a i).clump) T := by
  have p := paid_pair a d u
  have b : Budget T := fun i => (u i).budget
  have c (i) := ((u i).counted.cost.trans (Rank.base ..).1).trans (u i).rank
  have q := (p.snd.snd.snd.pair p.fst).seq (Call.paid_assay _ b c)
  exact q.seq ((Assay.paid_query _).fst.mono
    (fun i => ((u i).counted.right.area.trans (Rank.base ..).1).trans (u i).rank))

end NR15.Root.Cargo.Reopen
