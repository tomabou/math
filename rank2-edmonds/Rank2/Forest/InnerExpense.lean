import Rank2.Forest.Inquiry

/-!
# Numerical budgets for a component
The lazy square term is incurred only for a positive construction.
A decision instead pays the supplied principal-block retrieval cost.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit PredictionCode Code

def side (k : ℕ) := 2*width k
def blockCost (k w : ℕ) := 1000*width k*(w+2)
def squareCost (k w : ℕ) := 10000000*(width k)^2*(w+2)

theorem prediction (k : ℕ) : feedW k ≤ 1000*(width k)^2 := by
  have hn : levels k ≤ k+2 := by
    have := Nat.log_le_self 2 (width k)
    unfold levels width at *
    omega
  have h := Nat.mul_le_mul_right (k*13) hn
  unfold feedW predictW Forecast.cost tableWork rowWork matCost width
  nlinarith only [h]

theorem exam_cost (k w j n : ℕ) :
    examW k w j n + 1 ≤ j + blockCost k w + 1000*(width k)^2 + n := by
  have he : fetchW k w j + 1 ≤ j+blockCost k w := by
    unfold fetchW blockCost width matCost
    nlinarith
  unfold examW
  have := prediction k
  omega

theorem find_cost (k : ℕ) : findW k ≤ 900000*(width k)^2 := by
  have he : predictW k ≤ 1000*(width k)^2 :=
    (Nat.le_add_left ..).trans (prediction k)
  unfold findW Sample.work
  unfold width at *
  nlinarith only [he]

theorem move_cost (k W : ℕ) :
    work k (side k) (side k) W ≤ 2000*(width k)^2+20*W := by
  unfold work slideW matCost side width
  nlinarith

theorem search_cost (k W w n : ℕ) :
    searchW k (side k) (side k) W w n ≤ squareCost k w + n + 20*W := by
  have ht : fetchW k w (matCost (k*2) (k*2) w) + 903000*(width k)^2 ≤
      squareCost k w := by
    unfold fetchW squareCost matCost width
    nlinarith [Nat.zero_le (k*w),Nat.zero_le (k*k*w)]
  have := find_cost k
  have := move_cost k W
  have := prediction k
  unfold searchW constructW
  omega

end Rank2.Forest.Inner
