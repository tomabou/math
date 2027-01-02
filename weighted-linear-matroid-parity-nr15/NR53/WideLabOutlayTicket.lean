import NR53.WideLabOutlayIndex
import NR53.WideLabOutlayProduct
import NR53.WideLabTicketCompute

/-! Account for building and querying all history blocks, including the empty archive edge case. -/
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

section

include e in
theorem Scale.board (a : z.table.1 ≤ 128*η^12) (p : z.watch.1 ≤ 1000*η^12)
    (w : z.count ≤ 200*N) (u : n ≤ 200*N) (pos : 0 < z.table.1 → 0 < n) :
    Pack.Invoice (9/4+δ) (z,n) (outlay δ η N) := by
  refine ⟨?_,?_,pos,fun _ => ?_⟩
  · rw [Pack.fee,mul_comm]
    exact e.area (n:=z.count) p (by omega)
  · have g := e.area_bound (show z.table.1 ≤ 1000*η^12 by omega)
      (show n ≤ 1000*N by omega) ((logFactor_mono w).trans
        (by omega : logFactor (200*N) ≤ 8*logFactor (200*N)))
    rw [mul_assoc] at g
    exact g.trans e.room_small
  · exact e.bare (m:=z.table.1) (n:=z.table.1+n) (by omega) (by have := e.room;omega)

namespace Size
include v e
theorem above : Pack.Invoice (9/4+δ) (b.high,b.dim) (outlay δ η N) :=
  e.board v.high (by change b.cut.1 ≤ _;have := v.list;omega)
    (by change b.upper.source.count ≤ _;have := v.new;omega) v.screen_lt v.live

theorem below : Pack.Invoice (9/4+δ) (b.low,b.width) (outlay δ η N) :=
  e.board v.low (by change b.active.1 ≤ _;have := v.changes;omega)
    (by change b.tape.1 ≤ _;have := v.old;omega) v.wide v.back

end Size

end

/-! Preparation of the selection script, all flags and all per-axis cofactor rows is scalar-costed. -/
namespace Size

include v e

theorem received : Notice.Fits b.notice (outlay δ η N) := by
  refine ⟨?_,(v.above e).size,(v.below e).size,?_⟩
  · rw [Notice.tally,Notice.mass,mul_comm]
    exact e.area (m:=b.active.1) (n:=b.raw.count)
      (by have := v.changes;omega) (by have := v.raw_lt;omega)
  have g := e.area_bound (by have := v.num;omega : b.raw.plan.1 ≤ 1000*η^12)
    (by have := v.screen_lt;omega : b.dim ≤ 1000*N)
    ((logFactor_mono v.raw_lt).trans
      (by omega : logFactor (200*N) ≤ 8*logFactor (200*N)))
  rw [mul_assoc] at g
  exact g.trans e.room_small

theorem dispatch : NR53.Wedge.Spin.Deferred.Ledger.Masks.charge b.notice.script.1 ≤ outlay δ η N := by
  have a := e.area_small (by have := v.num;omega : b.raw.plan.1 ≤ 1000*η^12)
    (by have := v.screen_lt;omega : b.dim ≤ 1000*N)
  have u := e.short (by have := v.raw_lt;omega : b.raw.count ≤ 1000*N)
  change (b.raw.count:ℝ) + ↑(b.raw.plan.1*b.dim) + b.raw.plan.1 + 1 ≤ _
  rw [Nat.cast_mul]
  unfold outlay
  linarith [e.floor, Nat.cast_nonneg (α:=ℝ) b.dim]

theorem gather :
    (b.raw.plan.1:ℝ) ≤ outlay δ η N ∧ (b.dim:ℝ) ≤ outlay δ η N ∧
      (b.raw.plan.1:ℝ)*b.dim ≤ outlay δ η N :=
  ⟨v.slot_count e,v.screen_size e,e.rectangle (by have := v.num;omega)
    (by have := v.screen_lt; omega)⟩

end Size

end NR53.Wedge.Spin.Deferred.Ledger.Masks
