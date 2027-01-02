import NR15.Gross.Cash
import NR15.Gross.Measure
import NR15.Gross.Direct
import NR15.Tier.QdTrials
import NR53.TieLabReviewFee
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gross


open NR53
open scoped Classical
variable {N R H m n d W j l h r b k w u v Q B A M Z t y : ℕ}
  {δ : ℝ}
local notation "L" => logFactor N

local notation "f₀" => N * logFactor N
set_option maxHeartbeats 540000
local notation "a₀" => area N R H m
variable (s : Scale N R H)

open NR53.Repair.Actual NR53.Repair.Actual.Forest

theorem to_label (v n d : ℕ) :
    (v:ℝ) + Review.cost 0 n d 0 = (label v n d:ℝ) := by
  unfold Review.cost Review.weight label
  push_cast
  ring

theorem to_speed (W h m : ℕ) :
    120000000 * Observed.rate W h * (m:ℝ) = ((120000000*rate W h*m:ℕ):ℝ) := by
  unfold Observed.rate rate
  push_cast
  rfl

theorem to_direct (n d h W l : ℕ) :
    Transmit.charge n d h W l = (direct n d h W l : ℝ) := by
  unfold Transmit.charge direct;push_cast;rfl

namespace Scale
include s

theorem payoff (p : 0 ≤ δ) (a : a₀ ≤ t) (q : n ≤ N) (r : d ≤ R) (x : v ≤ N)
    (g : h ≤ 64*H) (e : R*W ≤ 3*N*H) :
    (v:ℝ) + Review.cost 0 n d 0 + 120000000*Observed.rate W h*(m:ℝ) ≤
      2*cash δ N R t := by
  rw [to_label,to_speed,two_mul]
  exact add_le_add (s.cash_le p (s.labels a q r x)) (s.cash_le p (s.speeds a g e))

theorem moves (p : 0 ≤ δ) (a : a₀ ≤ t) (q : n ≤ N) (r : d ≤ R) (g : h ≤ 64*H)
    (e : R*W ≤ 3*N*H) :
    Transmit.charge n d h W (148*m) ≤ cash δ N R t := by
  rw [to_direct];exact s.cash_le p (s.steps a q r g e)

theorem paths (p : 0 ≤ δ) (a : a₀ ≤ t) (q : n ≤ N) (r : v ≤ 16*H) (g : h ≤ 64*H) :
    Transmit.trialsCost n v h ≤ cash δ N R t := by
  rw [Transmit.trialsCost,to_direct];exact s.cash_le p (s.trials a q r g)

theorem fund (p : 0 ≤ δ) (a : a₀ ≤ t) : (f₀:ℝ) ≤ cash δ N R t := by
  rw [← Nat.cast_mul]
  exact s.cash_le p (enlarged (b:=1) (by decide) (by rw [one_mul,mul_comm]) ((s.ab m).trans a))
end Scale

end NR15.Gross
