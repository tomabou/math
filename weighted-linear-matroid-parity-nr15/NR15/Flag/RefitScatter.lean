import NR15.Tier.TsJournal
import NR15.Root.MdBefore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Front NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched NR53.Branched.Refill NR53.Branched.Rescan.Period NR53.Branched.Rounds
open NR53.Phys NR53.Phys.Bands NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR15.Root Finset
open NR53.Repair.Actual.Middle.Veil NR53.Repair.Actual.Middle.Veil.Release
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d N H M g : ℕ}
    {x : Cabinet F} {δ : ℝ} {ι : Type*}
    {n₀ d₀ N₀ H₀ M₀ g₀ : ι → ℕ} {y : ι → Cabinet F}

structure Scatter (n d N H M g : ℕ) (x : Cabinet F) : Prop where
  source : Observed.Source n d x
  size : Release.Room n d N H x
  verified : Release.Verified n d (Observed.stack n x).1 (Observed.stack n x).2.2
    (Uncut.thin x).2 (Roll.depth (Roll.layer x))
  scope : 2*(n+H*H) ≤ N
  rank : 28*d+5 ≤ H*H
  scale : 14 ≤ H
  count : (Observed.stack n x).1.1 ≤ 10*n
  shallow : 2*(M*M) ≤ H → Release.Permission n d N H g x

def bill (δ : ℝ) (N H M : ℕ) := Release.time N H + Tilt.allowance δ N H M

namespace Scatter
variable [NeZero n] (v : Scatter n d N H M g x)
include v

theorem cap :
    ArchiveSpace (H*H) N n d (Observed.stack n x).1.1 (Roll.depth (Roll.layer x)) := by
  have c := v.rank
  have z := v.scope
  have h := v.scale
  have w := v.count
  have j : 196 ≤ H*H := Nat.mul_le_mul h h
  refine ⟨by omega,by omega,by omega,by omega,?_,v.size.log v.source⟩
  exact (show (Observed.stack n x).1.1 ≤ 165*N by omega).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos _))

theorem archive (e : 0 < δ) :
    archiveBill δ (parcel n d x) 0 (Roll.depth (Roll.layer x)) ≤ Tilt.extra δ N H := by
  have y := v.cap.pages e
  have b : #(rowSet n (Retie.lit n d)) = d := Observed.row_count v.size.rank
  exact (Pages.Compressed.price_mono e le_rfl le_rfl b.le (Nat.zero_le _) le_rfl).trans
    (y.trans (mul_le_mul_of_nonneg_left (trimmed_plain ..) (by norm_num)))

theorem local_time (e : 0 < δ) : Release.time N H ≤ bill δ N H M := by
  refine le_add_of_nonneg_right ?_
  unfold Tilt.allowance
  split
  · exact le_rfl
  exact zero_le_one.trans ((Nat.one_le_cast.mpr (by have := v.scope;have := NeZero.pos n;omega :
    1 ≤ N)).trans ((v.cap.short e).trans ((le_mul_of_one_le_left
      (Nat.cast_nonneg _ |>.trans (v.cap.short e)) (by norm_num : (1:ℝ) ≤ 3824)).trans
      (mul_le_mul_of_nonneg_left (trimmed_plain ..) (by norm_num)))))

end Scatter
end NR15.Flag.Refit
