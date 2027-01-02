import NR15.Root.MeasureInflate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Measure
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {s r a d L b ℓ : ℕ} {u v C : ℝ}
open NR15.Root.Board (Phase.budget)

variable (h : Good N R g ε)

open NR15.Cost
include h

theorem Good.log : (logFactor (dark N R):ℝ) ≤ pad N := by
  exact_mod_cast (logFactor_mono (h.basis.fit.trans (Nat.le_succ _))).trans (log_up N)

theorem Good.factor :
    (dark N R:ℝ)^ε ≤ (R:ℝ)^ε * (pad N:ℝ) := by
  unfold dark
  rw [Nat.cast_mul,mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((rpow_le_rpow_of_exponent_le (pad_one N) h.small).trans_eq (Real.rpow_one _))
    (by positivity)

theorem Good.rate :
    extraRate (up N) (dark N R) (pad N) ε ≤
    8 * (pad N:ℝ)^6 * (N:ℝ) * (R:ℝ)^ε := by
  have z : (pad N:ℝ) + 1 ≤ 2 * pad N := by linarith only [pad_one N]
  unfold extraRate Band.factor up
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*(pad N:ℝ))^2 * (N*pad N:ℝ) *
        ((R:ℝ)^ε*pad N*pad N*(2*(pad N:ℝ))) := by
      gcongr
      all_goals first | exact z | exact h.factor | exact Nat.cast_le.mp h.log
    _ = _ := by ring

theorem Good.miles :
    Mileage.unit (up N) R ε ≤ (pad N:ℝ)^2 * (N:ℝ) * (R:ℝ)^ε := by
  have x : logFactor R ≤ pad N := by
    have := logFactor_mono h.room
    unfold pad;omega
  unfold Mileage.unit up
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x)
    (by positivity : 0 ≤ (N*pad N:ℝ))) (by ring_nf;exact le_rfl)

end NR15.Root.Measure
