import Rank2.OnlinePhase.Interface

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


variable {η : ℝ}

theorem width_eq (m : ℕ) : width m = m+1 := Nat.add_comm _ _

theorem same_span (m : ℕ) : span m = Tariffs.logFactor m := by
  unfold span limit Tariffs.logFactor levels
  rw [width_eq]

theorem price (η : ℝ) (hw : width m*width m ≤ w) :
    fee m ≤ 6 * Tariffs.loss η m ^ 8 * w := by
  have hp := (show 0 < (m+1)^2 by positivity).trans_le (square m)
  have hs : span m ≤ Tariffs.loss η m := by
    rw [same_span]
    exact Nat.le_add_right ..
  rw [width_eq,←sq] at hw
  have hr : reserve m ≤ Tariffs.loss η m ^ 8 * w :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hs 8) hw
  rw [Nat.mul_assoc]
  unfold fee
  omega

theorem duration (U : Assets f d m p) (j : Design m n p) :
    fee m + Numerical.duration (Finance.multiplier f m) j U ≤
      Tariffs.phase (Finance.coefficient f+6) f.η m j.rate := by
  have hb := j.terms.bound
  have hv : width m*width m ≤ width m*Tariffs.logFactor m*j.rate :=
    j.terms.dense.trans (Nat.mul_le_mul_right _ (hb.trans
      (Nat.le_mul_of_pos_right _ (Finance.log_pos m))))
  exact (Nat.add_le_add (price f.η hv) (Finance.duration U j)).trans_eq
    (by unfold Tariffs.phase; ring)

theorem localDuration (U : Assets f d m p) (j : Design m n p) (Y Z : Memory m p) :
    fee m + Loop.fee (Finance.multiplier f m) j U Y (some Z) ≤
      Tariffs.still (Finance.coefficient f+6) f.η m j.block j.rate (drop Y Z) := by
  have hv : width m*width m ≤ Tariffs.start m+j.block*j.rate+drop Y Z*j.rate :=
    j.terms.dense.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  exact (Nat.add_le_add (price f.η hv) (Finance.stationary U j Y Z)).trans_eq
    (by unfold Tariffs.still; ring)

end Rank2.OnlinePhase

