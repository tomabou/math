import GMP.Time.Search.VEBDictionary

/-!
# Polynomial addresses at the rounded universe size
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

def bits (n : ℕ) := Nat.clog 2 (2*n)
def layers (n : ℕ) := bits (bits n)

theorem radix_eq (h : ℕ) : radix h = 2^(2^h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [radix,ih,← Nat.pow_add,Nat.pow_succ 2 h,Nat.mul_two]

theorem bits_lower (n : ℕ) : 2*n ≤ 2^(bits n) :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl

theorem bits_upper {n : ℕ} (hn : 0 < n) : 2^(bits n) < 4*n := by
  cases h : bits n with
  | zero => rw [pow_zero]; omega
  | succ r =>
    have lt : r < Nat.clog 2 (2*n) := by change r < bits n; omega
    rw [pow_succ]
    have := Nat.pow_lt_of_lt_clog lt
    omega

theorem enough {n : ℕ} (hn : 0 < n) : n < radix (layers n) := by
  have h := bits_lower (bits n)
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show bits n ≤ 2^(layers n) by unfold layers; omega)
  rw [radix_eq]
  have := bits_lower n
  omega

theorem bounded_radix {n : ℕ} (hn : 0 < n) : radix (layers n) ≤ (4*n)^4 := by
  have top := bits_upper hn
  have pos : 0 < bits n := by
    have := bits_lower n
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,pow_zero] at this
    omega
  have le := bits_upper pos
  rw [radix_eq]
  calc
    _ ≤ 2^(4*bits n) := Nat.pow_le_pow_right (by decide) le.le
    _ = (2^bits n)^4 := by rw [Nat.mul_comm,Nat.pow_mul]
    _ ≤ (4*n)^4 := Nat.pow_le_pow_left top.le _

end GMP.Search.VEB

