import FastLDMI.Execution.ScalarBound.Raise
import FastLDMI.Execution.ScalarBound.Capacity
import FastLDMI.ReductionShape

/-! # A bound using only the original dimensions and absolute input weights -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

open Reduction.Physical LDMI Driver.Shield

/-- For the public algorithm the reserve multiplier is 64. This
quantity is used only in proofs, and is never passed to the program. -/
def envelope (N W : Nat) := 2^19 * (64 * (421*N))^3 * (W+1)

theorem limit_le (n x y W : Nat) :
    limit (64 * dim n x y) W ≤ envelope (inputSize n x y) W := by
  have z : 16 * (2^15:Nat) = 2^19 := by decide
  unfold limit width envelope
  rw [← Nat.mul_assoc,← Nat.mul_assoc,z]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (dim_bound n x y)) _

theorem indices (n x y : Nat) :
    labels n x y ≤ 421 * inputSize n x y :=
  (labels_le n x y).trans (dim_bound n x y)

end FastLDMI.Scaling.ScalarBound

