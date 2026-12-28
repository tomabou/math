import GMP.Queries.Bounds.Sizes

/-!
# Uniform numeric parameters of the three hierarchies
-/

namespace GMP.Queries.Bounds

open GMP.Cost GMP.Shell.Meta Levels
open Keys (Bit)

variable {n m ℓ p w : ℕ}

theorem room_pow (w d : ℕ) : room w ^ d = magnitude w d := pow_mul _ _ _ |>.symm

theorem room_small (w : ℕ) : room w ≤ magnitude w exponent := by
  unfold room magnitude exponent
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room_scale (w d : ℕ) (le : d ≤ exponent) : room w ^ d ≤ magnitude w exponent := by
  rw [room_pow]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w le)

namespace Input

variable (h : Input n m ℓ p)

include h

theorem two : 2 ≤ room (Time.width n) := by
  have := h.vertices
  have := enough n
  omega

theorem channels_le : channels (Time.width n) ℓ ≤ magnitude (Time.width n) exponent := by
  have c := (Nat.mul_le_mul_left 2 h.short).trans (enough _)
  exact (Nat.mul_le_mul c h.lanes).trans (by
    rw [← pow_succ']
    exact room_scale _ _ (by decide))

theorem entries_le : entries n m (Time.width n) ≤ magnitude (Time.width n) exponent := by
  have c := (Nat.le_add_right (numRows n m) 2).trans h.size_pow
  exact (Nat.mul_le_mul c h.lanes).trans (by
    rw [← pow_add]
    exact room_scale _ _ (by decide))

theorem fits : Schedule.Fits (frame (Time.width n) ℓ p) (length n m)
    (entries n m (Time.width n)) (Time.width n) exponent := by
  have s := room_small (Time.width n)
  have two := h.two
  have a : arity ≤ room (Time.width n)^6 :=
    (show arity ≤ 2^6 by decide).trans (Nat.pow_le_pow_left two _)
  refine ⟨⟨two.trans s,h.channels_le,a.trans (room_scale _ _ (by decide)),?_,?_,?_⟩,
    h.positive,h.height,rfl,h.entries_le,h.size_pow.trans (room_scale _ _ (by decide))⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) h.height).trans s
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (stride_le _)).trans s
  · exact h.short.trans ((show n ≤ room (Time.width n) by have := enough n; omega).trans s)

end Input
end GMP.Queries.Bounds
