import NR15.Root.MdFolioCheckout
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


open NR53.Wedge.Spin.Deferred.Circuit

variable {r : Flip.Request F} {m l w : ℕ}

theorem altered (r : Flip.Request F) :
    (enumerate (Flip.changed r) r.1.1).1 ≤
      (enumerate r.2 r.1.1).1 + (enumerate r.1.2.1 r.1.1).1 := by
  have a (u : Mem Bool) : (enumerate u r.1.1).1 = NR15.Compact.Size u r.1.1 :=
    (NR15.Compact.built u _).size
  rw [a,a,a]
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i h
  obtain ⟨b,z⟩ := mem_filter.mp h
  rw [Flip.changed,tab_in _ _ (mem_range.mp b)] at z
  by_cases t : r.2 i = true
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨b,t⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨b,by simpa only [ite_eq_right t] using z⟩))

theorem heightBound (r : Flip.Request F) :
    Flip.height (Flip.build r) ≤ r.1.1 ∧
    Flip.height (Flip.build r) ≤ (enumerate r.2 r.1.1).1 + (enumerate r.1.2.1 r.1.1).1 := by
  constructor
  · exact max_le (NR15.Compact.built r.2 r.1.1).bound
      (NR15.Compact.built (Flip.changed r) r.1.1).bound
  exact max_le (Nat.le_add_right _ _) (altered r)

theorem paint_size (a : LiftIn F) :
    (enumerate (Ledger.trimmed a).2.1 (Ledger.trimmed a).1).1 =
      (enumerate (currentColor a) (currentWidth a)).1 := by
  exact (row_number (σ:=Bands.colors (currentWidth a) (currentColor a))
    rfl (fun i => tab_in _ _ i.isLt)).trans
      (row_number rfl (fun _ => rfl)).symm

theorem trim_eq (x : Reopen F) :
    Ledger.trimCost x.receipt = (x.visibleRows:ℝ)*((x.updated.1:ℝ)+1) := by
  unfold visibleRows
  change Ledger.trimCost x.receipt =
    ((enumerate (Ledger.trimmed x.receipt).2.1 (Ledger.trimmed x.receipt).1).1:ℝ)*
      ((currentWidth x.receipt:ℝ)+1)
  rw [paint_size]
  rfl

theorem readingCount (e : x.ask.1.1 = Ledger.span x.wide) :
    (Flip.build x.ask).2.1.1 = x.count := by
  change (enumerate x.tags x.ask.1.1).1 = _
  rw [e]
  rfl

theorem tall (e : x.ask.1.1 = Ledger.span x.wide)
    (u : (enumerate x.ask.1.2.1 x.ask.1.1).1 ≤ x.high*x.high)
    (v : x.count ≤ 128*(x.high*x.high)) :
    Flip.height (Flip.build x.ask) ≤ (64*x.high)*(64*x.high) := by
  have y := (heightBound x.ask).2
  change Flip.height (Flip.build x.ask) ≤
    (Flip.build x.ask).2.1.1 + (enumerate x.ask.1.2.1 x.ask.1.1).1 at y
  rw [readingCount e] at y
  rw [show 64*x.high*(64*x.high) = 4096*(x.high*x.high) by ring]
  omega

end NR15.Root.Cargo.Reopen
