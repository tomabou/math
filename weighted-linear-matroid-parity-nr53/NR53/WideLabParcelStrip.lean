import NR53.WideLabParcelRoute
import NR53.WideLabCartonStrata
import NR53.WideLabPackStripPay

/-! Only the headers and the supplied watch lists are used to decide the two families of boundaries. -/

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

def stub (p : Scroll.Page) : Postorder.Job F :=
  archiveJob (p.1,p.2,fun _ _ => 0)

theorem fixed_stub : Fixed F (stub (F:=F)) := by
  let x := Fixed.var (F:=F) (X:=Scroll.Page)
  let z := (Fixed.lit (X:=Scroll.Page) (0:F)).empty.empty
  exact (x.fst.pair (x.snd.pair z)).pair
    ((Fixed.int 0).empty.pair ((Fixed.bit false).empty.pair z))

include v e

theorem upper_strip : Paid F I₀ (fun i => (u i).high) Λ :=
  (watched v e).seq (Pack.paid_upper _ (fun i => (e i).money)
    (fun i => (v i).top_count (e i)))

theorem lower_strip : Paid F I₀ (fun i => (u i).low) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have h : Budget Λ := fun i => (e i).money
  have d := x.fst.snd.fst.fst.fst.snd.fst
  have y := (d.pair (enumerated v e)).seq
    (paid_image _ h (fun i => (v i).active_count (e i)))
  have w := (plan v e).seq (Agenda.paid_ends _ h (fun i => (v i).list_count (e i)))
  have j := (page v e).thenFixed fixed_stub h
  have r := x.fst.fst.fst.fst.fst.fst.fst.fst.snd
  let a := fun i => (stub (F:=F) (Scroll.page (u i).tape),(u i).height,
    (u i).orders.plan.ends,(u i).requests)
  have z : Paid F I₀ a Λ := j.pair (r.pair (w.pair y))
  refine z.seq (Pack.paid_lower a h (fun i => (v i).list_count (e i)) ?_)
  intro i
  have k := (v i).old_index (e i)
  rw [← Carton.tape_size (b₂:=u i) rfl] at k
  exact k

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
