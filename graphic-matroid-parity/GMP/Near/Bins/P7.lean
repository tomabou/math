import GMP.Near.Bins.Price

/-!
# P7 for the uniform bin algorithm

The left-hand side multiplies a single state's bound by the
maximum number of states. No factor for the height of a union
graph is used in initialization or rebuilding.
-/

namespace GMP.Near.Bins

variable {x : Epoch} {b d L P W : ℕ}

structure Sizes (x : Epoch) (b d L : ℕ) : Prop where
  positive : 0 < b
  parts : Bins.parts (file x.1) = b^20
  cuts : x.2.size ≤ d*b
  copies : L ≤ d*b^17

theorem Sizes.effort_le (h : Sizes x b d L) (ok : Correct x)
    (hw : 0 < W) (gate : P+1 ≤ d*W) :
    b*effort x L P ≤ factor d*((b^18*W)*units b (heads x) (length x.1)) := by
  have s : slots x ≤ heads x*b^80+x.2.size*(heads x+length x.1/b^20) := by
    rw [ok.slots_eq,binCount,bins,volume,h.parts]
    change heads x*(b^20*b^20*b^20*b^20)+_ ≤ _
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  have price := state_le h.positive hw h.cuts h.copies gate s
  unfold effort fuel
  rw [h.parts]
  refine (Nat.mul_le_mul_left b price).trans_eq ?_
  rw [Nat.mul_left_comm b,← Nat.mul_assoc b,← Nat.mul_assoc b,← Nat.pow_succ']

theorem Sizes.constant_work (h : Sizes x b d L) (ok : Correct x) (gate : P+1 ≤ d) :
    b*effort x L P ≤ factor d*((heads x+1)*b^98+b^19*(length x.1/b^20)) := by
  have price := h.effort_le ok Nat.one_pos (gate.trans_eq (Nat.mul_one d).symm)
  refine price.trans_eq (congrArg (factor d * ·) ?_)
  rw [Nat.mul_one,units,Nat.mul_add,Nat.mul_left_comm (b^18),← Nat.pow_add,
    ← Nat.mul_assoc (b^18),← Nat.pow_succ]

theorem Sizes.linear_work (h : Sizes x b d L) (ok : Correct x) (gate : P+1 ≤ d*b) :
    b*effort x L P ≤ factor d*((heads x+1)*b^99+length x.1) := by
  refine (h.effort_le ok h.positive gate).trans (Nat.mul_le_mul_left _ ?_)
  rw [← Nat.pow_succ,units,Nat.mul_add,Nat.mul_left_comm (b^(Nat.succ 18)),← Nat.pow_add,
    ← Nat.mul_assoc (b^(Nat.succ 18)),← Nat.pow_succ]
  exact Nat.add_le_add_left (Nat.mul_div_le _ _) _

theorem Sizes.initial_work {y : Feed} (h : Sizes x b d L) (f : Records y (file x.1)) :
    overhead y ≤ length x.1+y.2.1+2*(heads x+1)*b^80 := by
  rw [← f.overhead,startSize,size,bins,volume,h.parts,← Nat.pow_add,← Nat.pow_add,
    ← Nat.pow_add,(show range (file x.1) = y.2.1 by rw [range,f.header]; rfl)]
  change length x.1 + heads x + y.2.1 + heads x * b^80 + 1 ≤ _
  rw [Nat.mul_assoc 2]
  have one := Nat.le_mul_of_pos_right (heads x+1) (pow_pos h.positive 80)
  have two : heads x*b^80 ≤ (heads x+1)*b^80 := Nat.mul_le_mul_right (b^80) (Nat.le_succ (heads x))
  omega

end GMP.Near.Bins
