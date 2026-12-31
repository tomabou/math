import NR53.WideLabParcelProbes
import NR53.WideLabPullExpense
import NR53.WideLabInvocationLow
import NR53.WideLabInvocationOrigin

/-! Replay the lower change of basis and read support rows from the two boards. -/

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

variable (P : ProductSpec F (9/4+δ) (fun n b => b ≤ n)) (hs : 2 < 9/4+δ)
include v e P hs

theorem replay (p : 0 < δ) (t : δ ≤ 1/2) :
    Paid F I₀ (fun i => (u i).roll (u i).raw.plan.1 (u i).probes.1) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have k := (script v e).fst.fst.snd.fst.fst
  have w := x.fst.pair (k.pair (probes v e P hs).fst)
  exact w.seq ((Pull.paid_program p t (fun i => (v i).charge)).mono (fun i => (e i).benefit))

theorem main (p : 0 < δ) (t : δ ≤ 1/2) :
    Paid F I₀ (fun i => (u i).main) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have r := x.fst.snd.fst.fst.fst
  have d := x.snd.snd.snd
  have w := r.pair ((d.fst.pair d.snd.fst).pair (replay v e P hs p t))
  exact w.seq (paid_contact _ (fun i => (e i).money) (fun i => (v i).aux_size (e i))
    (fun i => (v i).contact_charge (e i)))

theorem ordinary : Paid F I₀ (fun i => (u i).ordinary) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have d := x.snd.fst.fst.fst.fst.fst.fst.snd.fst.fst.fst
  have r := x.fst.snd.fst.fst.fst
  have y := x.fst.fst.snd.snd.pair x.snd.snd.fst
  have w := d.pair (r.pair (y.pair (probes v e P hs).snd))
  exact w.seq (paid_ordinary _ (fun i => (e i).money) (fun i => (v i).ordinary_charge (e i)))

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
