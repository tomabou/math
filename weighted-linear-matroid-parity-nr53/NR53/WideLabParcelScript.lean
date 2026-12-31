import NR53.WideLabParcelStrip
import NR53.WideLabTicketCompute

/-! Prepare the postorder schedule, boundary list and coefficients to be requested before recovery. -/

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

theorem raw : Paid F I₀ (fun i => (u i).raw) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have d := x.snd.fst.fst.fst.fst.fst.fst.snd.fst.fst.fst
  have g := (orders v e).seq
    ((Agenda.paid_layout _).mono (fun i => (v i).directions (e i)))
  exact (g.pair d).pair (((upper_strip v e).pair (lower_strip v e)).pair
    x.fst.snd.fst.fst.fst.snd.fst)

theorem notice : Paid F I₀ (fun i => (u i).notice) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have y := x.snd.fst
  have l := ((raw v e).pair x.fst.snd).pair ((plan v e).pair y.snd.snd.snd)
  have t := y.fst.fst.fst.fst.fst.snd.fst.snd
  exact l.pair (((prior v e).pair (enumerated v e)).pair
    (y.snd.snd.fst.pair (t.pair x.snd.snd.fst)))

theorem script :
    Paid F I₀ (fun i => ((u i).notice.script,(u i).notice.choices)) Λ :=
  (notice v e).seq (Notice.paid _ (fun i => (e i).money) (fun i => (v i).received (e i)))

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
