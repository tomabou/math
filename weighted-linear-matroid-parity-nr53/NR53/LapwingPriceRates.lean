import NR53.LapwingCycleSolver
import NR53.TieLabMeterCeiling
import NR53.LapwingFreightPrice

/-! One opening pays the clean sheet and shipment. Repricing uses the larger exponent only when observed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Renew Period.Stock.Meter
variable {i : Call F}

variable {H : ℕ}
  {s t : Frame i} {j : ℕ}
open Wedge.Spin.Deferred.Ledger Hidden
variable {E : ℕ}

def opening (δ : ℝ) (u N : ℕ) := Shipment.fare δ u N
def repairFee (E u N : ℕ) := Feed.ceiling E u (200*N)

theorem fee_pos (δ : ℝ) (u N : ℕ) : 0 ≤ opening δ u N := by
  unfold opening Shipment.fare openPrice entryFee
  positivity

theorem repair_pos (E u N : ℕ) : 0 ≤ repairFee E u N := by
  unfold repairFee Feed.ceiling Feed.amountDue Feed.basic
  positivity

theorem fee_bound (δ : ℝ) (u N E : ℕ) :
    opening δ u N ≤ (1000000002*18:ℝ) * Stock.Meter.price δ u (200*N) 15 (E+1) := by
  have w : (1:ℝ) ≤ logFactor (200*N) := Nat.one_le_cast.mpr (logFactor_pos _)
  have t : (logFactor N:ℝ) ≤ logFactor (200*N) :=
    Nat.cast_le.mpr (logFactor_mono (by omega))
  have l : 1+17*(logFactor N:ℝ) ≤ 18*(logFactor (200*N):ℝ)^(E+1) := by
    have r : (logFactor (200*N):ℝ) ≤ (logFactor (200*N):ℝ)^(E+1) :=
      le_self_pow₀ w (Nat.succ_ne_zero E)
    linarith
  have q : entryFee δ u N 15 ≤ (u:ℝ)^15 * Interval.rate δ u (200*N) := by
    unfold entryFee Interval.rate Ordinary.Route.multiplier
    rw [show ((200*N:ℕ):ℝ) = 200*(N:ℝ) by norm_num]
    have b : 0 ≤ (N:ℝ)*((u^12:ℕ):ℝ)^δ*u^15*(logFactor (200*N):ℝ)^2 := by positivity
    linarith
  unfold opening Shipment.fare openPrice Stock.Meter.price
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 1000000002))
    l (by positivity) (by unfold Interval.rate Ordinary.Route.multiplier; positivity))
    (by apply le_of_eq; ring)

theorem repair_bound (h : 0 ≤ δ) (p : 0 < u) (N E : ℕ) :
    repairFee E u N ≤ (41020*(8:ℝ)^E) * Stock.Meter.price δ u (200*N) 16 (E+1) := by
  refine (repair_price p h E (200*N)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold Stock.Meter.price
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr (logFactor_pos _)) (Nat.le_succ _))
    (by unfold Interval.rate Ordinary.Route.multiplier; positivity)

def rates (F : Type) [Field F] [DecidableEq F] (h : 0 < δ) (E : ℕ) :
    Rates F δ 200 (opening δ) (repairFee E) :=
  ⟨E+1,1000000002*18,41020*(8:ℝ)^E,by decide,by norm_num,by positivity,
    fun i => ⟨fee_pos ..,fee_bound ..⟩,
    fun i => ⟨repair_pos ..,repair_bound h.le i.mid.scope.positive _ _⟩⟩

end NR53.Branched.Rescan.Outer.MiddleRun
