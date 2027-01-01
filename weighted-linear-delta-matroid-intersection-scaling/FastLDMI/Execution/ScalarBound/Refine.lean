import FastLDMI.Execution.ScalarBound.Capacity

/-! # Every arithmetic operand in a refinement of every signed coordinate -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

open Safe

variable {p : Pending X m} {u : Stage X S m}

theorem argument_safe (hn : 0 < n) (h : Bounded n W p) :
    Safe m (limit n W) (argumentCode X m) p := by
  unfold argumentCode
  refine src.l.l.pair (src.l.r.pair (table fun i => ?_))
  have a := h.digit i
  have v := h.mark
  have e := positive (W:=W) hn
  refine num.mul ((src.l.r.r.fetch src.r).l.sub src.l.l.r ?_) ?_ <;>
    simp only [binary,small,id,limit] <;> omega

theorem ask_again (hn : 0 < n) (h : Bounded n W u.1) :
    Safe m (limit n W) (refiningCode X S m) u := by
  have e := positive (W:=W) hn
  have f := h.place
  unfold refiningCode
  refine num.less src.l.r.l ?_
  simp only [small,limit]
  omega

theorem advance_safe (hn : 0 < n) (h : Bounded n W u.1) :
    Safe m (limit n W) (advanceStageCode X S m) u := by
  have v := h.place
  have d := h.positive
  unfold advanceStageCode
  refine (src.l.r.l.half ?_).bind
    ((src.l.l.l.pair (src.r.pair (table fun i => ?_))).pair src.l.r)
  · simp only [small,id,limit]
    omega
  · have e := h.residue i
    refine src.l.r.finer (src.l.l.l.r.r.fetch src.r)
      (positive hn) ?_ (h.digit i) ?_ <;> simp only [id] <;> omega

theorem next_safe (hn : 0 < n) (h : Bounded n W u.1) :
    Safe m (limit n W) (nextArgCode X S m) u :=
  (left.seq (argument_safe hn h)).pair right

theorem forget_safe (a : Stage X S m × S) :
    Safe m b (forgetCode X S m) a :=
  src.l.l.pair right

end FastLDMI.Scaling.ScalarBound

