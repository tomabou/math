import NR53.WideLabParcelScript
import NR53.WideLabPackHistoryPay
import NR53.WideLabDocketGather

/-! Evaluate the two compressed histories independently and gather the requested coefficients. -/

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

theorem above :
    Paid F I₀ (fun i => readStubs (u i).above) Λ :=
  ((watched v e).seq (Pack.pay_high P hs _ (fun i => (v i).above (e i))
    (fun i => (v i).top_count (e i)) (fun i => (v i).high_area (e i)))).seq
      (pay_readStubs _ (fun i => (e i).money) (fun i => (v i).new_count (e i)))

set_option maxHeartbeats 600000 in
theorem below :
    Paid F I₀ (fun i => readStubs (u i).below) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have n := x.fst.fst.fst.fst.fst.fst.fst.fst.fst
  have l : Budget (fun i => 8*(logFactor (200*N₀ i):ℝ)) := by
    intro i
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast logFactor_pos _)
  have w := ((lower_strip v e).pair n).pair (lower v e).snd
  have d := w.seq (Pack.pay_low P hs _ (fun i => (v i).below (e i)) l
    (fun i _ j => (v i).pile j) (fun i => (v i).low_area (e i)))
  exact d.seq (pay_readStubs _ (fun i => (e i).money) (fun i => (v i).old_count (e i)))

theorem probes : Paid F I₀ (fun i => (u i).probes) Λ := by
  have r := (notice v e).pair (script v e).fst.fst.snd.fst
  have s := (above v e P hs).pair (below v e P hs)
  exact (r.pair s).seq (paid_gathered _ (fun i => (e i).money) (fun i => (v i).gather (e i)))

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
