import FastLDMI.Execution.ScalarBound.Prepare

/-! # Every arithmetic argument and intermediate result of table preparation -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

open Safe

theorem preparation (x : X) {c : Fin m → Int} (hn : 0 < n)
    (h : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    Safe m (limit n W) (prepareCode X m) ((x,n,c),counter n (bits n)) := by
  unfold prepareCode
  have s := bits_le hn
  have t := dimension (W:=W) hn
  refine (num.mul src.r.r.r ?_).bind <|
    ((num.mul src.r ?_).add num ?_).bind <|
    ((num.mul src.l.l.l.r.l ?_).mul ((src.r.add src.l.r ?_).add num ?_) (scale_factor hn)).bind <|
      ((src.l.l.l.l.l).pair src.l.r).pair <|
        table fun i => (src.l.r.mul (src.l.l.l.l.l.r.r.fetch src.r) (mul_cell hn (h i)))
  all_goals simp only [id,counter,binary,small,limit] <;> omega

end FastLDMI.Scaling.ScalarBound

