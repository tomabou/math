import GMP.Queries.Schedule.Result
import GMP.Shell.Meta
import GMP.Tour.Setup

/-!
# Sizes of the shared tables for short and intermediate lengths

A panel uses the same global slot range as the sweep. We allocate
two bits per bit of the color label, so that a second way of
indexing the same row never adds an axis to the geometric search.
-/

namespace GMP.Queries.Bounds

open GMP.Cost GMP.Shell.Meta Levels
open Keys (Bit)

variable {n m ℓ p w : ℕ}

def arity : ℕ := 64
def exponent : ℕ := 32
def bits (w : ℕ) := 32*w
def channels (w ℓ : ℕ) := 2*ℓ*(2*bits w)
def length (n m : ℕ) := numRows n m + 2
def entries (n m w : ℕ) := numRows n m * (2*bits w)
def frame (w ℓ p : ℕ) := Schedule.form (channels w ℓ) arity p w ℓ
def room (w : ℕ) := 2^w

structure Input (n m ℓ p : ℕ) : Prop where
  vertices : 0 < n
  pairs : 0 < m
  dense : n ≤ 4*m
  simple : m ≤ n^4
  positive : 0 < ℓ
  short : ℓ ≤ n
  horizon : p ≤ n+1
  start : 0 < p

theorem enough (n : ℕ) : 2*n ≤ room (Time.width n) := Nat.le_pow_clog (by decide) _

theorem width_le (n : ℕ) : Time.width n ≤ room (Time.width n) :=
  (GMP.Outer.width_le n).trans (by have := enough n; omega)

theorem length_ge (n m : ℕ) : Tour.room n m ≤ length n m := by
  unfold Tour.room length numRows numRecords Tree.capacity
  omega

theorem row_eq (n m : ℕ) : numRows n m = 14*m+6*n+6 := by
  unfold numRows numRecords Tree.capacity
  omega

namespace Input

variable (h : Input n m ℓ p)

include h

theorem size : length n m ≤ 46*m := by
  rw [length,row_eq]
  have := h.dense
  have := h.pairs
  omega

theorem size_pow : length n m ≤ room (Time.width n)^10 := by
  have two : 2 ≤ room (Time.width n) := by have := enough n; have := h.vertices; omega
  have lim := h.simple.trans (Nat.pow_le_pow_left
    (show n ≤ room (Time.width n) by have := enough n; omega) _)
  rw [show 10 = 6+4 from rfl,pow_add]
  exact h.size.trans (Nat.mul_le_mul ((show 46 ≤ 2^6 by decide).trans
    (Nat.pow_le_pow_left two _)) lim)

theorem bits_pos : 0 < bits (Time.width n)/2 := by
  have := Time.width_pos h.vertices
  unfold bits
  omega

theorem colors : numRows n m < 2^(bits (Time.width n)/2) := by
  have z := h.size_pow
  rw [room,← pow_mul,length] at z
  have le : 2^(Time.width n*10) ≤ 2^(bits (Time.width n)/2) :=
    Nat.pow_le_pow_right (by decide) (by unfold bits; omega)
  omega

theorem log_rows : (numRows n m).log2 ≤ bits (Time.width n) := by
  have v : numRows n m ≠ 0 := by rw [row_eq]; omega
  have e := (Nat.log2_lt v).mpr h.colors
  omega

theorem height : Levels.height p ≤ Time.width n :=
  (Nat.clog_monotone 2 h.horizon).trans (Outer.bisection_width n)

theorem lanes : 2*bits (Time.width n) ≤ room (Time.width n)^7 := by
  have two : 2 ≤ room (Time.width n) := by have := enough n; have := h.vertices; omega
  rw [show 7 = 6+1 from rfl,pow_succ]
  exact (show 2*bits (Time.width n) ≤ 2^6*Time.width n by unfold bits; omega).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left two _) (width_le n))

end Input
end GMP.Queries.Bounds
