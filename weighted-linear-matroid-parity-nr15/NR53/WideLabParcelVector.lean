import NR53.WideLabParcelReplay
import NR53.WideLabInvocationPaid

/-! Recover both sets of columns in batched matrix products and mix them according to the schedule. -/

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

theorem vectors (p : 0 < δ) (t : δ ≤ 1/2) :
    Paid F I₀ (fun i => (u i).vectors) Λ := by
  have y := script v e
  have w : Paid F I₀ (fun i => (u i).calls) Λ :=
    y.fst.fst.pair (y.snd.pair ((main v e P hs p t).pair (ordinary v e P hs)))
  exact w.seq (Duo.paid P hs _ (fun i => (v i).dual (e i)))

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
