import GMP.Press.Advanced

/-!
# The time line and its reserve

In the second regime one small tour change is recorded per success.
For a corrected tour the same success may cost a number of changes
linear in the number of successes so far.
-/

namespace GMP.Press

open GMP.Cost GMP.Panels GMP.Queries

variable {n k cap day i j q a b c d : ℕ} {ε : Bool}


def turns (ε : Bool) (cap : ℕ) := if ε then 2*cap else 1
def width (k cap : ℕ) (ε : Bool) := turns ε cap * (2*k+1)
def wall (k cap : ℕ) (ε : Bool) := Tracks.wall (width k cap ε)

theorem positive (used : day < cap) (ε : Bool) (k : ℕ) : 0 < width k cap ε := by
  have : 0 < cap := by omega
  unfold width turns
  split <;> positivity

theorem turns_le (used : day < cap) (ε : Bool) :
    2*(if ε then day else 0)+1 ≤ turns ε cap := by
  unfold turns
  split <;> omega

theorem wall_fit (hn : 0 < n) (len : 2*k+1 ≤ n)
    (work : cap*(2*k+1) ≤ n) (t : i ≤ n+1) :
    i * wall k cap ε ≤ 2^Tracks.span n := by
  apply (Nat.mul_le_mul_right _ t).trans
  apply Tracks.capacity_le hn
  change turns ε cap * (2*k+1) ≤ n*(n+1)
  have two := Nat.mul_le_mul_left n (show 2 ≤ n+1 by omega)
  unfold turns
  split
  · rw [Nat.mul_assoc]; omega
  omega

theorem edit_fit (used : day < cap)
    (size : q ≤ 4*(2*(if ε then day else 0)+1)*(2*k+1)) : q ≤ 32*width k cap ε := by
  have e := Nat.mul_le_mul_right (2*k+1) (turns_le used ε)
  rw [Nat.mul_assoc 4] at size
  unfold width
  omega

theorem edit_room (small : q ≤ 32*width k cap ε) :
    2*q+1 ≤ wall k cap ε := by
  change 2*q+1 ≤ 64*width k cap ε+1
  omega

def advance (days k fee : ℕ) := days*((k+1)*fee)

theorem decline (used : day < cap) (k fee : ℕ) :
    advance (cap-day) k fee = advance (cap-(day+1)) k fee + (k+1)*fee := by
  rw [advance,advance,show cap-day = (cap-(day+1))+1 by omega,Nat.succ_mul]

end GMP.Press
