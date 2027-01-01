import FastLDMI.Execution.ScalarBound.Unit

/-! # Bounding all arithmetic on one signed digit, including either branch -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

namespace Safe
variable {x : A} {f g : A → Int} {u : Code f} {v : Code g}

theorem sign (a : Safe m (16*b) u x) (c : Safe m (16*b) v x)
    (p : 1 ≤ b) (h : (f x).natAbs ≤ b) (j : (g x).natAbs ≤ b) :
    Safe m (16*b) (u.sign v) x := by
  unfold Code.sign
  refine cond (a.less num ?_) ((num.sub num ?_).pair (a.add c ?_)) (num.pair a) <;>
    simp only [small,binary] <;> omega

theorem finer {w : A → Digit} {d : Code w}
    (a : Safe m (16*b) u x) (c : Safe m (16*b) d x)
    (p : 1 ≤ b) (h : (f x).natAbs ≤ b)
    (j : (w x).1.natAbs ≤ b) (k : (w x).2.natAbs ≤ b) :
    Safe m (16*b) (u.finer d) x := by
  unfold Code.finer
  refine cond (c.r.less a ?_) ((c.l.add c.l ?_).pair c.r)
    (((c.l.add c.l ?_).add num ?_).pair (c.r.sub a ?_)) <;>
    simp only [small,binary] <;> omega

end Safe

end FastLDMI.Scaling.ScalarBound

