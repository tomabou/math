import NR53.WideLabOutlayDepth
import NR53.WideLabHiddenPayProject
import NR53.TieLabObserveLeaves

/-! Compute the real lower stacks on demand and read all headers while skipping dense coefficient rows. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
open Finset Nested Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open scoped Classical
open Branched Branched.Rescan.Period Branched.Rescan.Period.Hidden
open Phys Phys.Reader Phys.Reader.Collect Phys.Reader.Collect.Splitter
open Front Front.Pile Pack
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
    {η N n m r s q k j : ℕ} {b : Carton F} {ι : Type*}
    {u : ι → Carton F} {η₀ N₀ : ι → ℕ} {T : ι → ℝ} {z : Pack.Strip}

variable (v : ∀ i, Size (u i) (η₀ i) (N₀ i) δ)
    (e : ∀ i, Scale δ (η₀ i) (N₀ i))
local notation "Λ" => (fun i => outlay δ (η₀ i) (N₀ i))
local notation "I₀" => (fun i => Carton.physical (u i))

include v e

theorem lower :
    Paid F I₀ (fun i => Uncut.thin (u i).lib) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have h := x.fst.fst
  exact ((h.snd.fst.pair h.fst).seq
    (paid_keep _ (fun i => (e i).money) (fun i => (v i).origin (e i)))).congr
    (fun _ => thin_keep ..)

theorem page :
    Paid F I₀ (fun i => Scroll.page (u i).tape) Λ := by
  let y := fun i => Roll.layer (u i).lib
  have g (i) : Rapid.Good (y i).1.1.1 (y i) := (v i).original.room.start.rapid
  have r := lower v e
  have l : Paid F I₀ (fun i => Rapid.stripLayer (y i)) Λ :=
    r.fst.fst.fst.fst.pair (r.fst.fst.fst.snd.pair r.snd)
  exact l.seq ((Scroll.opening y g).mono (fun i => (v i).scroll (e i)))

theorem prior :
    Paid F I₀ (fun i => (u i).prior) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have r := x.fst.fst.fst
  have h : Budget Λ := fun i => (e i).money
  exact (r.thenFixed Repair.Actual.Observed.fixed_depot h).seq
    (Branched.Window.paid_leaf _ h (fun i => (v i).origin (e i)))

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
