import FastLDMI.Execution.ScalarBound.Digit
import FastLDMI.Global.Concrete.Places

/-! # A single polynomial bound, linear in the absolute weight bound -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

def limit (n W : Nat) := 16 * width n W

theorem dimension (hn : 0 < n) : 1026 * n ≤ width n W := (split_width hn).2

theorem positive (hn : 0 < n) : 1 ≤ width n W := by
  have := dimension (W:=W) hn
  omega

theorem amplitude (hn : 0 < n) :
    amplify n (quota n) ≤ width n W ∧ sourceBound n W ≤ width n W := by
  have e := (split_width (W:=W) hn).1
  unfold peak at e
  have p : 0 < amplify n (quota n) := Nat.mul_pos (by omega) (by omega)
  have x := Nat.le_mul_of_pos_left (sourceBound n W) p
  have y := Nat.le_mul_of_pos_right (amplify n (quota n))
    (show 0 < sourceBound n W by unfold sourceBound;omega)
  omega

theorem input (hn : 0 < n) {a : Int} (h : a.natAbs ≤ sourceBound n W) :
    a.natAbs ≤ width n W ∧ ((amplify n (quota n) : Int)*a).natAbs ≤ width n W := by
  have e := (split_width (W:=W) hn).1
  have u := amplified_bound h
  exact ⟨Nat.le_trans h (amplitude hn).2,by omega⟩

theorem counter_limit (hn : 0 < n) {k : Nat} (h : k ≤ bits n) :
    (power k).natAbs ≤ 2*n := by
  change (2:Nat)^k ≤ _
  cases k with
  | zero => rw [Nat.pow_zero];omega
  | succ k =>
    have := (bits_test hn k).mpr h
    rw [Nat.pow_succ]
    omega

end FastLDMI.Scaling.ScalarBound

