import NR53.WideLabBoxesWidth
import NR53.Charge
import NR53.WideLabHiddenPort

/-! A common budget pays for metadata, rectangular products and the two sparse response batches. -/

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

def outlay (δ : ℝ) (η N : ℕ) : ℝ := 100000000000000000 * entryFee δ η N 15

structure Scale (δ : ℝ) (η N : ℕ) : Prop where
  small : 0 < δ
  bound : δ ≤ 1/2
  rank : 0 < η
  room : η^12 ≤ N

theorem Size.scale (a : Size b η N δ) (u : 0 < δ) (v : δ ≤ 1/2) :
    Scale δ η N := ⟨u,v,a.original.positive,a.original.broad⟩

namespace Scale
variable (e : Scale δ η N)
include e

theorem rank_pos : 0 < η^12 := pow_pos e.rank _
theorem one : 0 < N := e.rank_pos.trans_le e.room
theorem two : (2:ℝ) ≤ 9/4+δ := by linarith [e.small]

theorem growth :
    WideChoice.tariff (9/4+δ) (η^12) N * (logFactor (200*N):ℝ)^2 ≤ entryFee δ η N 15 := by
  rw [← plain_rate δ e.rank]
  exact mul_le_mul_of_nonneg_right (WideChoice.use_plain ..) (sq_nonneg _)

theorem scalar :
    ((N*η^12*logFactor (200*N)^2:ℕ):ℝ) ≤ entryFee δ η N 15 := by
  rw [Nat.mul_comm N,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow _ 2]
  exact (mul_le_mul_of_nonneg_right (WideChoice.cover e.rank_pos e.two) (sq_nonneg _)).trans e.growth

theorem floor : 1 ≤ entryFee δ η N 15 :=
  (Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos e.one e.rank_pos)
    (pow_pos (logFactor_pos _) 2))).trans e.scalar

theorem setup : Hidden.reserve δ (η^12) N ≤ 10000000000000000 * entryFee δ η N 15 :=
  (port_bound e.small e.bound e.rank_pos).trans
    (mul_le_mul_of_nonneg_left e.growth (by norm_num))

theorem benefit : entryFee δ η N 15 ≤ outlay δ η N := by
  exact le_mul_of_one_le_left (zero_le_one.trans e.floor) (by norm_num)

theorem money : 1 ≤ outlay δ η N := e.floor.trans e.benefit

end Scale

end NR53.Wedge.Spin.Deferred.Ledger.Masks
