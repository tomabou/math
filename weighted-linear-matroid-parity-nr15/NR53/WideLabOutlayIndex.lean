import NR53.WideLabOutlayBasic
import NR53.WideLabScrollOpening
import NR53.WideLabPackStripPay
import NR53.WideLabAgendaLayoutPay
import NR53.WideLabPackHistoryPay

/-! Count scalar scans on at most one thousand rank blocks and one thousand ambient widths. -/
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

namespace Scale
variable (e : Scale δ η N)

include e

theorem area_bound (a : m ≤ 1000*η^12) (b : n ≤ 1000*N)
    (d : r ≤ 8*logFactor (200*N)) :
    ((m:ℝ)+1)*((n:ℝ)+1)*r ≤ 10000000 * entryFee δ η N 15 := by
  have x : m+1 ≤ 1001*η^12 := by have := e.rank_pos;omega
  have y : n+1 ≤ 1001*N := by have := e.one;omega
  have u := (Nat.mul_le_mul (Nat.mul_le_mul x y) d)
  have w : (m+1)*(n+1)*r ≤ 10000000*(N*η^12*logFactor (200*N)^2) := by
    refine u.trans ?_
    rw [show 1001*η^12*(1001*N)*(8*logFactor (200*N)) =
      8016008*(N*η^12*logFactor (200*N)) by ring,sq]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ (logFactor_pos _)))
  exact le_trans (by exact_mod_cast w) (mul_le_mul_of_nonneg_left e.scalar (by norm_num))

theorem area_small (a : m ≤ 1000*η^12) (b : n ≤ 1000*N) :
    ((m:ℝ)+1)*((n:ℝ)+1) ≤ 10000000 * entryFee δ η N 15 := by
  simpa only [Nat.cast_one,mul_one] using e.area_bound a b
    (by have := logFactor_pos (200*N); omega : 1 ≤ 8*logFactor (200*N))

theorem short (a : n ≤ 1000*N) : (n:ℝ)+1 ≤ 10000000 * entryFee δ η N 15 := by
  simpa using e.area_small (Nat.zero_le _) a

theorem room_small : 10000000 * entryFee δ η N 15 ≤ outlay δ η N := by
  exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans e.floor)

theorem short_le (a : n ≤ 1000*N) : (n:ℝ) ≤ outlay δ η N :=
  le_trans (le_add_of_nonneg_right zero_le_one) ((e.short a).trans e.room_small)

theorem area (a : m ≤ 1000*η^12) (b : n ≤ 1000*N) :
    ((m:ℝ)+1)*((n:ℝ)+1) ≤ outlay δ η N :=
  (e.area_small a b).trans e.room_small

theorem rectangle (a : m ≤ 1000*η^12) (b : n ≤ 1000*N) :
    (m:ℝ)*n ≤ outlay δ η N :=
  (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
    (by positivity) (by positivity)).trans (e.area a b)

end Scale

/-! The ambient, output, and old header scans fit a common primitive-operation budget. -/
section
variable (v : Size b η N δ) (e : Scale δ η N)
namespace Size

section

include v
theorem wide : b.width ≤ 200*N := v.original.room.width
theorem screen_lt : b.dim ≤ 200*N := v.screen.trans v.wide
theorem raw_lt : b.raw.count ≤ 200*N := v.report.1

include e
theorem origin : (b.width:ℝ) ≤ outlay δ η N :=
  e.short_le (by have := v.wide;omega)
theorem screen_size : (b.dim:ℝ) ≤ outlay δ η N :=
  (Nat.cast_le.mpr v.screen).trans (v.origin e)
theorem old_count : (b.tape.1:ℝ) ≤ outlay δ η N :=
  e.short_le (by have := v.old;omega)
theorem new_count : (b.upper.source.count:ℝ) ≤ outlay δ η N :=
  e.short_le (by have := v.new;omega)
theorem list_count : (b.cut.1:ℝ) ≤ outlay δ η N :=
  e.short_le (by have := v.list;have := e.room;omega)
theorem active_count : (b.active.1:ℝ) ≤ outlay δ η N :=
  e.short_le (by have := v.changes;have := e.room;omega)
theorem top_count : (b.upper.ranges.1.1:ℝ) ≤ outlay δ η N :=
  e.short_le (by have := v.cuts;have := e.room;omega)
theorem slot_count : (b.raw.plan.1:ℝ) ≤ outlay δ η N :=
  e.short_le (by have := v.num;have := e.room;omega)

theorem scroll : 2*readerFee (Roll.layer b.lib) + b.tape.1 ≤ outlay δ η N := by
  have p := ((v.original.room.reader δ).trans e.setup)
  have q := e.short (n:=b.tape.1) (by have := v.old;omega)
  change readerFee (Roll.layer b.lib) ≤ _ at p
  unfold outlay
  linarith [e.floor]

theorem directions : Agenda.cost b.orders ≤ outlay δ η N := by
  rw [Agenda.cost,Agenda.pass,← Nat.cast_add,mul_comm]
  exact e.area (m:=b.cut.1) (n:=b.upper.source.count+b.tape.1)
    (by have := v.list;omega) (by have := v.old;have := v.new;omega)

end

/-! The old stop index inspects only active row axes when comparing adjacent directives. -/
section

include v e

theorem old_index :
    indexFee (Pack.lights b.width b.height,archiveJob b.tape) ≤ outlay δ η N := by
  have w := Carton.tape_size (b₂:=b) rfl
  have p : b.height ≤ η^12 := v.original.room.rank
  have u := e.short (n:=b.width) (by have := v.wide;omega)
  let a := (Bands.rowSet b.width (Pack.lights b.width b.height)).card
  have t : a ≤ 1000*η^12 := (lights_card ..).trans (by omega)
  have x := e.area_small t (n:=b.tape.1) (by have := v.old;omega)
  unfold indexFee rowBill
  dsimp only
  rw [w]
  change (b.width:ℝ)+1 + (b.tape.1:ℝ)*(a+1) ≤ _
  unfold outlay
  linarith [e.floor, Nat.cast_nonneg (α:=ℝ) a]

theorem high_area :
    Pack.area b.high.table.1 b.dim * (logFactor b.upper.ranges.1.1:ℝ) ≤ outlay δ η N := by
  have t : logFactor b.upper.ranges.1.1 ≤ 8*logFactor (200*N) := by
    refine (logFactor_mono (show b.upper.ranges.1.1 ≤ 200*N from ?_)).trans (by omega)
    have := v.cuts;have := e.room;omega
  exact (e.area_bound (by have := v.high;omega : b.high.table.1 ≤ 1000*η^12)
    (by have := v.screen_lt;omega : b.dim ≤ 1000*N) t).trans e.room_small

theorem low_area :
    Pack.area b.low.table.1 b.width * (8*(logFactor (200*N):ℝ)) ≤ outlay δ η N := by
  have a := e.area_bound (by have := v.low;omega : b.low.table.1 ≤ 1000*η^12)
    (by have := v.wide;omega : b.width ≤ 1000*N) (le_refl _)
  rw [Nat.cast_mul,Nat.cast_ofNat] at a
  exact a.trans e.room_small

end

end Size
end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
