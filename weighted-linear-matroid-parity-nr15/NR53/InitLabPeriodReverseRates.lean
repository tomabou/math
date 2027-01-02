import NR53.InitLabPeriodReverseWork
import NR53.TierUnits

/-! The ordinary reversal and the extra directory scans fit fourteen powers of the block parameter in the existing interval units. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
namespace Reversal
variable {a : Reversal F} {x : I → Reversal F}

variable {M : ℕ}

theorem rate_nonneg (δ : ℝ) (u M : ℕ) : 0 ≤ NR53.Interval.rate δ u M := by
  unfold NR53.Interval.rate Ordinary.Route.multiplier
  positivity

theorem base_rate (e : 0 < δ) (h : 1 ≤ u) (p : 200*N ≤ M) :
    base u N ≤ (u:ℝ)^14 * NR53.Interval.rate δ u M := by
  have a : (u:ℝ)^12 ≤ (u:ℝ)^14 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr h) (by decide)
  have b : 1 ≤ ((u^12:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.one_le_pow _ _ h)) e.le
  have c : (N:ℝ) ≤ M := Nat.cast_le.mpr (by omega)
  have g : (logFactor (200*N):ℝ) ≤ logFactor M := Nat.cast_le.mpr (logFactor_mono p)
  unfold base NR53.Interval.rate Ordinary.Route.multiplier
  rw [mul_assoc]
  exact mul_le_mul a
    (mul_le_mul (c.trans (le_mul_of_one_le_left (by positivity) b))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) g _) (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem ordinary_rate (δ : ℝ) (u : ℕ) (p : 200*N ≤ M) :
    Wave.ordinaryFee δ u N ≤ (u:ℝ)^14 * NR53.Interval.rate δ u M := by
  have c : (N:ℝ) ≤ M := Nat.cast_le.mpr (by omega)
  have g : (logFactor (200*N):ℝ) ≤ (logFactor M:ℝ)^2 :=
    (Nat.cast_le.mpr (logFactor_mono p)).trans
      (le_self_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)) (by decide))
  calc
    _ ≤ (M:ℝ)*((u^12:ℕ):ℝ)^δ*(u:ℝ)^14*(logFactor M:ℝ)^2 := by
      unfold Wave.ordinaryFee
      gcongr
    _ = _ := by unfold NR53.Interval.rate Ordinary.Route.multiplier;ring

end Reversal
end Bound

end NR53.Branched.Rescan.Period
