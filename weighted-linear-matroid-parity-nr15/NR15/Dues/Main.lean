import NR15.Pier.Resources
import NR15.Deposit.Scale
import NR15.Root.HiPadding
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dues

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Root.High.Glide NR15.Flag.Aux NR15.Pier
variable (t : Digit.Stage F)
local notation "n₀" => total (size t)
local notation "r₀" => rank (size t)
local notation "h₁" => radius (size t)
local notation "L" => logFactor (total (size t))

theorem life_le {j : ℕ} (e : j ≤ maxClock t) : life t j ≤ Glide.batch t :=
  (min_le_left ..).trans (by have := radius_le t e; unfold Glide.batch;omega)

theorem life_sq {j : ℕ} (e : j ≤ maxClock t) : life t j*life t j ≤ r₀ :=
  (Nat.mul_le_mul (life_le t e) (life_le t e)).trans (by have := batch_hi t;omega)

theorem exp (e : 0 ≤ δ) (h : j ≤ maxClock t) (u : 4352 ≤ k) :
    Deposit.multiplier δ (wide t) (life t j) 16 ≤ Epoch.unit δ k (size t) := by
  have l := logFactor_mono (wide_total t)
  have p := logFactor_pos (wide t)
  have v : (logFactor (wide t)+1) * (128*logFactor (wide t)) * (16+1) ≤ Epoch.factor k n₀ := by
    calc
      _ ≤ (2*L)*(128*L)*(16+1) := by gcongr;omega
      _ = 4352*L^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Deposit.multiplier,Volume.rate,Epoch.unit]
  have w : ((logFactor (wide t):ℝ)+1)*((128*logFactor (wide t):ℕ):ℝ)*((16:ℕ)+1:ℝ)
      ≤ (Epoch.factor k n₀:ℝ) := by exact_mod_cast v
  rw [← mul_assoc, mul_right_comm _ (((life t j*life t j:ℕ):ℝ)^δ),
    mul_right_comm _ (((life t j*life t j:ℕ):ℝ)^δ)]
  exact mul_le_mul w (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (life_sq t h)) e)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

end NR15.Dues
