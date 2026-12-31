import NR53.WideLabReleasePayTag
import NR53.LapwingReceiptSpace
import NR53.WideLabHiddenPort
import NR53.SparsePressPacket

/-! Convert the dimensions of the restored table directly to a rectangular-product budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore.Pricing
open Branched Branched.Rescan Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
open Ledger.Masks Branched.Rescan.Period Branched.Rescan.Period.Bound
open Postorder.Split Contacts.Remap Hidden
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {u N k n r p h : ℕ} {B : Input F} {s : Script}
  {A : Mat F r p} {w : Fin p → ℤ} {J V : Selection p}
  {S : Selection r} {L : Prices r h} {l : Ordinary.Answer}
  {cap age : ℕ}

structure Scope (δ : ℝ) (u N : ℕ) : Prop where
  pos : 0 < u
  scale : u^12 ≤ N
  de : 0 < δ
  small : δ ≤ 1/2

def ceiling (δ : ℝ) (u N : ℕ) := (1000000000000:ℝ)*entryFee δ u N 15
def base (u N : ℕ) := ((u^12:ℕ):ℝ)*N*logFactor (200*N)

theorem Scope.scale_pos (a : Scope δ u N) : 0 < u^12 := pow_pos a.pos _
theorem Scope.size (a : Scope δ u N) : 0 < N := a.scale_pos.trans_le a.scale
theorem Scope.two (a : Scope δ u N) : 2 ≤ 9/4+δ := by linarith [a.de]

theorem Scope.base_fee (a : Scope δ u N) :
    base u N ≤ entryFee δ u N 15 := by
  have l : (1:ℝ) ≤ logFactor (200*N) := Nat.one_le_cast.mpr (logFactor_pos _)
  rw [← plain_rate δ a.pos]
  exact mul_le_mul (wide_cover a.scale_pos a.two)
    (le_self_pow₀ l (by decide)) (zero_le_one.trans l) (by unfold wideTime; positivity)

theorem Scope.large (a : Scope δ u N) :
    (N:ℝ) ≤ base u N := by
  have p : (1:ℝ) ≤ (↑(u^12:ℕ):ℝ) := Nat.one_le_cast.mpr a.scale_pos
  exact (le_mul_of_one_le_left (Nat.cast_nonneg N) p).trans
    (le_mul_of_one_le_right (by positivity : 0 ≤ (↑(u^12:ℕ):ℝ)*N)
      (Nat.one_le_cast.mpr (logFactor_pos _)))

theorem Scope.approve (a : Scope δ u N) {m : ℝ} {v : ℝ}
    (le : v ≤ m * base u N) (_g : 0 ≤ m) (b : m ≤ 1000000000000) :
    v ≤ ceiling δ u N :=
  le.trans (mul_le_mul b a.base_fee (by unfold base; positivity) (by norm_num))

theorem Scope.unpack (a : Scope δ u N) {m : ℕ} (b : m ≤ 512*(u^12))
    (c : n ≤ 512*N) :
    WideChoice.tariff (9/4+δ) m n ≤
      100000000000*wideTime (9/4+δ) (u^12) N := by
  have l : ((512:ℕ):ℝ)^(9/4+δ+1) ≤ 100000000000 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [a.small] : 9/4+δ+1 ≤ (4:ℕ))).trans ?_
    rw [Real.rpow_natCast]
    norm_num
  exact (WideChoice.grow (by decide : 0 < 512) b c a.two).trans
    (mul_le_mul l (WideChoice.use_plain ..) (WideChoice.nonneg ..) (by norm_num))

end NR53.Wedge.Spin.Deferred.Ledger.Restore.Pricing
