import FastLDMI.Execution.ScalarBound.Capacity

/-! # Sizing the price scale by doubling a scalar counter -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

open Safe

theorem start_size (x : Arg X m) :
    Safe m b (startCountCode X m) x :=
  src.r.l.pair (num.pair num)

theorem size_test (hn : 0 < n) {k : Nat} (hk : k ≤ bits n) :
    Safe m (limit n W) countingCode (counter n k) := by
  have := counter_limit hn hk
  have := dimension (W:=W) hn
  unfold countingCode
  refine src.r.l.le src.l ?_
  simp only [id,counter,small,limit]
  omega

theorem size_step (hn : 0 < n) {k : Nat} (hk : k ≤ bits n) :
    Safe m (limit n W) advanceCountCode (counter n k) := by
  have a := counter_limit hn hk
  have c := dimension (W:=W) hn
  have z := bits_le hn
  unfold advanceCountCode
  refine src.l.pair ((src.r.l.add src.r.l ?_).pair (src.r.r.add num ?_)) <;>
    simp only [counter,small,id,binary,limit] <;> omega

end FastLDMI.Scaling.ScalarBound

