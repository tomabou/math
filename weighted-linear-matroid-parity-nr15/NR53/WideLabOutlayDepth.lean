import NR53.WideLabOutlayIndex
import NR53.SumCode

/-! A binary search in one old stack is bounded by the combined mass of the old stacks. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Nested Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open scoped Classical
open Branched Branched.Rescan.Period Branched.Rescan.Period.Hidden
open Phys Phys.Reader Phys.Reader.Collect Phys.Reader.Collect.Splitter
open Front Front.Pile Pack
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
    {η N n m r s q k j : ℕ} {b : Carton F} {ι : Type*}
    {u : ι → Carton F} {η₀ N₀ : ι → ℕ} {T : ι → ℝ} {z : Pack.Strip}

variable (v : Size b η N δ) (e : Scale δ η N)

theorem one_stack (x : Front.Cabinet F) (i : ℕ)
    (h : i < (Roll.layer x).1.1.1) :
    ((Uncut.thin x).2 i).2.1 ≤ Roll.depth (Roll.layer x) := by
  let z := Roll.layer x
  exact Finset.single_le_sum (f:=fun j : Fin z.1.1.1 => (z.2.2 j.val).2.1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i,h⟩ : Fin z.1.1.1))

include v in
theorem Size.pile (h : j < b.width) :
    (logFactor ((Uncut.thin b.lib).2 j).2.1:ℝ) ≤ 8*(logFactor (200*N):ℝ) := by
  have d := (logFactor_mono (one_stack b.lib j h)).trans v.original.room.query
  exact_mod_cast d

end NR53.Wedge.Spin.Deferred.Ledger.Masks
