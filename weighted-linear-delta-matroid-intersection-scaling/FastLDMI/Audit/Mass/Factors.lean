import FastLDMI.Audit.Mass.Bits

/-! # Bit estimates by small polynomials in the public dimension -/

namespace FastLDMI.Audit.Mass
open History Scaling
noncomputable section
set_option maxHeartbeats 230000

variable {d n W r k a b : ℕ}

theorem bit_test (h : 0 < a) (u : a < 2^k) : bits a ≤ k := by
  by_contra! z
  exact Nat.not_le_of_gt u ((bits_test h k).mpr z)

theorem polynomial (h : 0 < a) (p : a ≤ 2^r * (d+1)^k * (W+1)) :
    bits a ≤ r + k*bits d + bits (W+1) := by
  refine bit_test h (p.trans_lt ?_)
  rw [pow_add,pow_add,Nat.mul_comm k,pow_mul]
  have g := Nat.pow_le_pow_left (show d+1 ≤ 2^bits d from bits_cover d) k
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left _ g) (bits_cover _) (by positivity)

theorem scaled (h : 0 < a) (p : a < 2^r * (d+1)^k) : bits a ≤ r + k*bits d := by
  apply bit_test h
  rw [pow_add,Nat.mul_comm k,pow_mul]
  exact p.trans_le <| Nat.mul_le_mul_left _ <|
    Nat.pow_le_pow_left (show d+1 ≤ 2^bits d from bits_cover d) k

theorem coefficient_bits (d : ℕ) : bits (coefficient d) ≤ 4 + bits d := by
  have p : coefficient d < 2^4 * (d+1)^1 := by
    rw [pow_one]
    unfold coefficient
    omega
  simpa only [one_mul] using scaled (by unfold coefficient;omega) p

theorem factor_bits (d : ℕ) : bits (factor d) ≤ 3 + bits d := by
  have p : factor d < 2^3 * (d+1)^1 := by
    rw [pow_one]
    unfold factor
    omega
  simpa only [one_mul] using scaled (base_le _) p

theorem digit_bits (d : ℕ) : bits (perDigit d) ≤ 13 + 4 * bits d := by
  refine scaled (one_digit d) ?_
  have h₁ := Nat.mul_le_mul (by omega : d ≤ d+1)
    (by unfold factor;omega : factor d ≤ 8*(d+1))
  have h₂ := Nat.mul_le_mul_left (32*(d+1)^3)
    (by unfold coefficient;omega : coefficient d + 8 ≤ 21*(d+1))
  have e : (d+1)*(8*(d+1)) = 8 * (d+1)^2 := by ring
  have f : 32*(d+1)^3*(21*(d+1)) = 672*(d+1)^4 := by ring
  rw [e] at h₁
  rw [f] at h₂
  have v : (d+1)^2 ≤ (d+1)^4 :=
    Nat.pow_le_pow_right (show 1 ≤ d+1 by omega) (show 2 ≤ 4 by decide)
  have u : 1 ≤ (d+1)^4 := Nat.pow_pos (Nat.succ_pos d)
  unfold perDigit extra
  omega


end
end FastLDMI.Audit.Mass
