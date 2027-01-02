import NR53.Reduction
import Mathlib.Tactic.Positivity

/-! Numeric part of W.1. The second argument of 'prefixCost' counts
unread low bits. A common length includes leading zeroes. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {α F : Type} {r p : ℕ}

def digits (r W : ℕ) := logFactor r + logFactor W + 3

theorem logFactor_pos (n : ℕ) : 1 ≤ logFactor n := Nat.log_pos (by decide) (by omega)

theorem logFactor_mono {n m : ℕ} (h : n ≤ m) : logFactor n ≤ logFactor m :=
  Nat.log_mono_right (by omega)

theorem digits_bound (r p W : ℕ) : digits r W ≤ 5 * logFactor (2*p+r) * logFactor W := by
  have hr := logFactor_mono (show r ≤ 2*p+r by omega)
  have hx := logFactor_pos (2*p+r)
  have hy := logFactor_pos W
  have hx' := Nat.mul_le_mul_left (logFactor (2*p+r)) hy
  have hy' := Nat.mul_le_mul_right (logFactor W) hx
  unfold digits
  rw [Nat.mul_assoc]
  omega

theorem digits_cover (r W : ℕ) : (r+1)*(2*W) < 2 ^ digits r W := by
  have hr : r+1 < 2^(logFactor r+1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+2)
    unfold logFactor
    omega
  have hw : W < 2^(logFactor W+1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (W+2)
    unfold logFactor
    omega
  rw [show digits r W = (logFactor r+1)+(1+(logFactor W+1)) by unfold digits; omega,
    pow_add,pow_add 2 1,pow_one]
  exact Nat.mul_lt_mul_of_le_of_lt hr.le (Nat.mul_lt_mul_of_pos_left hw (by decide))
    (by omega)

def prefixCost (c : α → ℤ) (k : ℕ) (i : α) : ℤ := c i / 2^k
def bitCost (c : α → ℤ) (k : ℕ) (i : α) : ℤ := prefixCost c k i % 2

theorem prefix_zero (c : α → ℤ) : prefixCost c 0 = c := by
  funext i
  simp [prefixCost]

theorem prefix_start {w : Fin p → ℤ} {W : ℕ} (h : ∀ j, (w j).natAbs ≤ W) :
    prefixCost (scaled r (expense w W : Orig r p → ℤ)) (digits r W) = fun _ => 0 := by
  funext i
  obtain ⟨lo,hi⟩ := expense_bounds h i
  apply Int.ediv_eq_zero_of_lt
  · exact mul_nonneg (by omega : 0 ≤ (r:ℤ)+1) lo
  · apply lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left hi (by omega : 0 ≤ (r:ℤ)+1))
    exact_mod_cast digits_cover r W

theorem prefix_succ (c : α → ℤ) (k : ℕ) (i : α) :
    prefixCost c k i = 2 * prefixCost c (k+1) i + bitCost c k i := by
  have h : prefixCost c (k+1) i = prefixCost c k i / 2 := by
    simp only [prefixCost, Int.ediv_ediv_of_nonneg (by positivity : (0:ℤ) ≤ 2^k), pow_succ]
  rw [h,bitCost]
  omega

theorem bit_bounds (c : α → ℤ) (k : ℕ) (i : α) :
    bitCost c k i = 0 ∨ bitCost c k i = 1 := by
  unfold bitCost
  omega

theorem digit_gap (c : α → ℤ) (k : ℕ) (z : α → Bool) (i : α) :
    4*prefixCost c k i - 2*workCost (prefixCost c (k+1)) z i =
      4*bitCost c k i + 8*mark z i := by
  rw [prefix_succ,workCost]
  ring

theorem digit_bounds (c : α → ℤ) (k : ℕ) (z : α → Bool) (i : α) :
    0 ≤ 4*prefixCost c k i - 2*workCost (prefixCost c (k+1)) z i ∧
    4*prefixCost c k i - 2*workCost (prefixCost c (k+1)) z i ≤ 12 := by
  rw [digit_gap]
  have := bit_bounds c k i
  unfold mark
  split <;> omega

end NR53
