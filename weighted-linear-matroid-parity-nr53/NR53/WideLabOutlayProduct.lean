import NR53.WideLabOutlayBasic

/-! One square-product tariff suffices for all the long and short sides used by the grouped passes. -/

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

theorem product (a : m ≤ 2000*η^12) (b : n ≤ 2000*N)
    (p : 0 ≤ (q:ℝ)) (l : q ≤ 5*logFactor (200*N)) :
    WideChoice.tariff (9/4+δ) m n * (q:ℝ) ≤ outlay δ η N := by
  have x := WideChoice.grow (by decide : 0 < 2000) a b e.two
  have y : ((2000:ℕ):ℝ)^(9/4+δ+1) ≤ 16000000000000 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by have := e.bound; linarith : 9/4+δ+1 ≤ (4:ℕ))).trans ?_
    rw [Real.rpow_natCast]
    norm_num
  let t := WideChoice.tariff (9/4+δ) (η^12) N
  let L := (logFactor (200*N):ℝ)
  have z : (q:ℝ) ≤ 5*L^2 := by
    have v : 1 ≤ L := Nat.one_le_cast.mpr (logFactor_pos _)
    refine le_trans (by unfold L; exact_mod_cast l : (q:ℝ) ≤ 5*L) ?_
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ v (by decide)) (by norm_num)
  have g : 0 ≤ t := WideChoice.nonneg ..
  have j := mul_le_mul (x.trans (mul_le_mul_of_nonneg_right y g)) z p
    (mul_nonneg (by norm_num) g)
  apply j.trans
  rw [show 16000000000000 * t * (5*L^2) = 80000000000000*(t*L^2) by ring]
  exact mul_le_mul (by norm_num) e.growth (mul_nonneg g (sq_nonneg L)) (by norm_num)

theorem bare (a : m ≤ 2000*η^12) (b : n ≤ 2000*N) :
    WideChoice.tariff (9/4+δ) m n ≤ outlay δ η N := by
  simpa only [Nat.cast_one,mul_one] using e.product a b (q:=1) (by norm_num)
    (by have := logFactor_pos (200*N);omega)

theorem batch (w : Grove) (h : w.live.card ≤ 48*η^12) (c : w.count ≤ 256*η^12)
    (a : w.width ≤ 600*N) :
    w.bill (9/4+δ) ≤ outlay δ η N := by
  rw [Grove.bill,← Nat.cast_add_one]
  have l := e.rank_pos
  have r := e.room
  apply e.product
  · unfold Grove.mass;omega
  · unfold Grove.breadth;omega
  · positivity
  have t := logFactor_scale (show w.width ≤ 3*(200*N) by omega)
  have := logFactor_pos (200*N)
  omega

end Scale

end NR53.Wedge.Spin.Deferred.Ledger.Masks
