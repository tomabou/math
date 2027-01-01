import FastLDMI.Global.Finder.Obligation

/-! # Rectangular balance for a sparse interval product -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable
    {M R L a n x y f h c : ℕ}

variable {m b k t e r : ℕ}

structure Box (M L n m : ℕ) : Prop where
  base : 0 < M
  factor : 0 < L
  cols : 0 < n
  rows : 0 < m
  low : n ≤ M^2
  high : m ≤ M^2

def stripe (M L n m : ℕ) := max 1 (min n m / (M*L))

namespace Box
variable (u : Box M L n m)
include u

theorem area : min n m ≤ M^2 := (min_le_left ..).trans u.low

theorem floorBound : min n m / (M*L) ≤ M := by
  have e := Nat.le_mul_of_pos_right M u.factor
  exact (Nat.div_le_div_left e u.base).trans
    ((Nat.div_le_div_right u.area).trans_eq (by rw [sq,Nat.mul_div_cancel _ u.base]))

theorem dim : stripe M L n m ^ 2 ≤ min n m := by
  unfold stripe
  rw [max_def]
  split
  · rw [sq]
    have e := u.floorBound.trans (Nat.le_mul_of_pos_right M u.factor)
    exact (Nat.mul_le_mul_left _ e).trans (Nat.div_mul_le_self _ _)
  rw [one_pow]; exact le_min u.cols u.rows

theorem width : min n m ≤ 2 * (M*L) * stripe M L n m := by
  have a := Nat.lt_mul_div_succ (min n m) (Nat.mul_pos u.base u.factor)
  have b := Nat.mul_le_mul_left (M*L)
    (show min n m / (M*L) + 1 ≤ 2*stripe M L n m by unfold stripe; omega)
  nlinarith only [a,b]

theorem volume : m*n ≤ M^2 * min n m := by
  rw [mul_comm,← min_mul_max,mul_comm (min n m)]
  exact Nat.mul_le_mul_right _ (max_le u.low u.high)

theorem front (z : stripe M L n m ^ 2 * t ≤ 2*n) :
    m*stripe M L n m*(t*stripe M L n m) ≤ 2*m*n := by
  have w := Nat.mul_le_mul_left m z
  nlinarith only [w]

theorem across (z : stripe M L n m ^ 2 * t ≤ 2*n) (size : n ≤ a) :
    m*stripe M L n m*t ≤ 4*rate M a L := by
  let d := stripe M L n m
  have h : 1 ≤ d := le_max_left ..
  have i : m*d*t*d ≤ 2*m*n := by
    have q : m*d*(t*d) ≤ 2*m*n := u.front z
    nlinarith only [q]
  have j : m*d*t ≤ 2*m*n := (Nat.le_mul_of_pos_right _ h).trans i
  rw [rate]
  change m*d*t ≤ _
  rcases min_choice a (M*L) with h'|h' <;> rw [h']
  · nlinarith only [j,Nat.mul_le_mul u.high size]
  apply Nat.le_of_mul_le_mul_right _ h
  have w := Nat.mul_le_mul_left (M^2) u.width
  change _ ≤ M^2*(2*(M*L)*d) at w
  nlinarith only [w,i,u.volume]

end Box

end Inventory

end
end FastLDMI.Global.Finder
