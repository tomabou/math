import FastLDMI.Execution.ScalarBound.Counter

/-! # Amplifying the individual costs using their scalar multiplier -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

open Safe

theorem scale_factor (hn : 0 < n) :
    binary (limit n W) (10 * (n : Int))
      ((2 * (256 * (bits n : Int)) + 2 + 256 * (bits n : Int)) + 1)
      ((10 * (n : Int)) * ((2 * (256 * (bits n : Int)) + 2 + 256 * (bits n : Int)) + 1)) := by
  have a := bits_le hn
  have g := dimension (W:=W) hn
  have e : ((amplify n (quota n) : Nat) : Int).natAbs ≤ width n W := by
    rw [Int.natAbs_natCast]
    exact (amplitude hn).1
  simp [amplify,base,quota] at e
  simp only [binary,small,limit]
  omega

theorem mul_cell (hn : 0 < n) {a : Int} (h : a.natAbs ≤ sourceBound n W) :
    let q := (10 * (n : Int)) * (2 * (256 * (bits n : Int)) + 2 + 256 * (bits n : Int) + 1)
    binary (limit n W) q a (q*a) := by
  have g := (amplitude (W:=W) hn).1
  have e : ((amplify n (quota n) : Nat) : Int).natAbs ≤ width n W := by
    rw [Int.natAbs_natCast]
    exact g
  have f := input hn h
  simp [amplify,base,quota] at f e
  simp only [binary,small,limit]
  omega

end FastLDMI.Scaling.ScalarBound

