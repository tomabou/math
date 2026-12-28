import GMP.Terrain.Installed
import GMP.Panels.Schedule.Budget

/-!
# Common cost bound for geometric and marker setup
-/

namespace GMP.Terrain

open GMP.Panels

def charge (A C : ℕ) : ℕ := 110000 + 5*A + 286*C

theorem bound {n m k : ℕ} (sh : Budget.Shape n m k) (A C : ℕ) {p q r : ℕ}
    (copied : p ≤ 19+8*Tree.capacity n m+40*m)
    (work : q ≤ stageCost n m A)
    (marked : r ≤ C*(1+Time.width (Tree.capacity n m))*(Tree.capacity n m+k+1)) :
    p+(q+r+1)+1 ≤ charge A C * (m*Time.width n) := by
  have pairs := sh.pairs
  have dense := sh.dense
  have len := sh.length_le
  have hw := Time.width_pos sh.vertices
  have mw := Nat.le_mul_of_pos_right m hw
  have cap : Tree.capacity n m ≤ 21*m := by unfold Tree.capacity; omega
  have hm : n+1 ≤ 5*(m*Time.width n) := by omega
  have first := Nat.mul_le_mul_left A hm
  rw [Nat.mul_left_comm A] at first
  have visit := Nat.mul_le_mul (show n+1 ≤ 5*m by omega)
    (show Time.width n+1 ≤ 2*Time.width n by omega)
  rw [Nat.mul_mul_mul_comm] at visit
  have markVol := Nat.mul_le_mul (show Tree.capacity n m+k+1 ≤ 26*m by omega)
    (show 1+Time.width (Tree.capacity n m) ≤ 11*Time.width n by have := sh.depth; omega)
  rw [Nat.mul_mul_mul_comm] at markVol
  rw [Nat.mul_assoc, Nat.mul_comm (1+_)] at marked
  have fee := marked.trans (Nat.mul_le_mul_left C markVol)
  rw [Nat.mul_left_comm C] at fee
  unfold stageCost regionCost at work
  rw [Nat.mul_assoc 3400] at work
  rw [charge,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 5 A, Nat.mul_assoc 286 C]
  omega

end GMP.Terrain
