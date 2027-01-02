import NR53.RivalLeg
import NR53.RetryCount

/-! Logarithmic allowance for the number of successive searches. -/
set_option autoImplicit false
namespace NR53.Interval
open Branched.Rounds (bits)

def factor (r : ℕ) := bits r + 1

theorem factor_pos (r : ℕ) : 0 < factor r := Nat.succ_pos _

theorem factor_le (r : ℕ) : factor r ≤ 3*logFactor r := by
  have := Nat.log_mono_right (b:=2) (show r ≤ r+2 by omega)
  have := logFactor_pos r
  unfold factor bits logFactor at *
  split <;> omega

end NR53.Interval
