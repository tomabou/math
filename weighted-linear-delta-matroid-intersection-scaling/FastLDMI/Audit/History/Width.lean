import FastLDMI.Audit.History.Projected
import FastLDMI.Audit.History.Run

/-! # An explicit bit estimate, including the displacement term

These are bounds and exponents in proof statements only. No bit limit
is required of a register and the solver never constructs the bounds. -/

namespace FastLDMI.Audit.History
open Scaling Numeric Global

variable {n d N W R D : ℕ} {K : Type} [Field K] [DecidableEq K]
    {m i : ℕ} {p : Global.Bank m i K} {l : List (Page p)}

def count (d W : ℕ) := 15 + 3 * bits d + bits (W+1)

def coefficient (d : ℕ) := 16 * d + 13

def diameter (d W D : ℕ) := coefficient d * limit d W (count d W) 0 D

def overheadBits (d W : ℕ) :=
  bits (coefficient d) + count d W * bits (factor d) + bits (feeCap d W + 1)

/-- The history-dependent part adds only the binary length of D+1. -/
theorem digits (d W D : ℕ) :
    diameter d W D < 2 ^ (overheadBits d W + bits (D+1)) := by
  have b : feeCap d W + 1 + D ≤ (feeCap d W + 1)*(D+1) := by
    rw [Nat.mul_add,Nat.add_mul,one_mul,mul_one]
    omega
  have c := Nat.mul_lt_mul_of_pos_right (bits_cover (feeCap d W+1)) (Nat.succ_pos D)
  have e := Nat.mul_lt_mul_of_pos_left (bits_cover (D+1)) (Nat.pow_pos (by decide :
    (0:ℕ)<2) : 0 < (2:ℕ) ^ bits (feeCap d W+1))
  have u := Nat.pow_le_pow_left (bits_cover (factor d)).le (count d W)
  have v := Nat.mul_lt_mul_of_le_of_lt u (b.trans_lt (c.trans e))
    (by positivity)
  unfold diameter overheadBits limit
  rw [Nat.mul_comm (count d W) (bits (factor d))]
  simp only [Nat.zero_add,Nat.pow_add,Nat.pow_mul,mul_assoc]
  exact Nat.mul_lt_mul_of_le_of_lt (bits_cover (coefficient d)).le v (by positivity)

theorem size_mono (hn : 0 < n) (size : n ≤ d) : bits n ≤ bits d := by
  by_contra! e
  exact Nat.not_lt_of_ge (((bits_test hn _).mpr e).trans size) (bits_cover d)

theorem fee_mono (hn : 0 < n) (size : n ≤ d) (W : ℕ) : feeCap n W ≤ feeCap d W := by
  have a : Driver.Shield.width n W ≤ Driver.Shield.width d W :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))
  have b : quota n ≤ quota d := Nat.mul_le_mul_left _ (size_mono hn size)
  unfold feeCap Dual.chargeLimit base
  omega

theorem dimension_bound (h : 0 < p.n) (size : p.n ≤ d) (W : ℕ) (l : List (Page p)) :
    ceiling p W l ≤ limit d W (count d W) 0 (displacement l) := by
  have k : horizon p.n W + 1 ≤ count d W := by
    have j := horizon_small (W:=W) h
    have g := size_mono h size
    unfold count
    omega
  have v : factor p.n ≤ factor d := by unfold factor; omega
  have u := fee_mono h size W
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left v _).trans
    (Nat.pow_le_pow_right (base_le d) k)) (by omega)

end FastLDMI.Audit.History
