import GMP.Near.Tiny.Shape

/-!
# Address length

All entries, including addresses with inconsistent ranks, are counted.
-/

namespace GMP.Near.Tiny

private theorem total (p a b c t : ℕ) :
    p^a*p^b*p^c*2^t*2^t*p = p^(a+b+(c+1))*2^(t*2) := by
  rw [Nat.mul_two, Nat.pow_add 2, Nat.pow_add p (a+b), Nat.pow_add p a b, Nat.pow_succ]
  ac_rfl

theorem capacity_eq (d : Shape) :
    capacity (header d) = radix d ^ (d.1*5+d.2*4+33) * 2^(cells d*2) := by
  exact total (radix d) (d.1*5) (d.2*4) 32 (cells d)

theorem capacity_le (d : Shape) :
    capacity (header d) ≤ 2^(24*radix d^4) := by
  rw [capacity_eq]
  have base : radix d ≤ 2^radix d := Nat.lt_two_pow_self.le
  have le : d.1*5+d.2*4+33 ≤ 22*radix d := by unfold radix; omega
  have hi : cells d ≤ radix d^4 :=
    Nat.pow_le_pow_left (by unfold unitSize radix; omega) 4
  have mid : radix d^2 ≤ radix d^4 := Nat.pow_le_pow_right (pos d) (by decide)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base _)).trans ?_
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul_left (radix d) le
  rw [show radix d*(22*radix d) = 22*radix d^2 by ring] at h
  omega

end GMP.Near.Tiny
