import GMP.Near.Scale.Jump
import GMP.Near.Tiny.Rates

/-!
# Sixth power of the physical extent in the packed regime
-/

namespace GMP.Near.Scale

variable {n b a c : ℕ} {d : Tiny.Shape}

set_option exponentiation.threshold 10001 in
theorem period_six (hn : 0 < n) (hb : 0 < b) (cut : b^10000 ≤ Time.width n) :
    period n b^6 ≤ 2^34 * Time.width n := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (Nat.zero_le _)
  let z := 2^34 * Time.width n
  have le : Time.width n ≤ z := Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)^34)
  have low : b^2880 ≤ z :=
    (Nat.pow_le_pow_right hb (by decide : 2880 ≤ 10000)).trans (cut.trans le)
  have high := Nat.pow_le_pow_left (jump_le hn) 3
  rw [← pow_mul,period,mul_pow,← pow_mul,← pow_mul,show 4*(6*4)=32*3 by decide,
    pow_mul (jump n) 32 3,pow_succ' _ 3]
  exact Nat.mul_le_mul low high

theorem period_large (n : ℕ) (_hb : 0 < b) : b ≤ period n b :=
  (Nat.le_self_pow (by decide : (120:ℕ) ≠ 0) b).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (jump_pos n) _))

def constant (a c : ℕ) := (a+c+2)^6*2^34

theorem radix_bound (hn : 0 < n) (hb : 0 < b) (cut : b^10000 ≤ Time.width n)
    (nodes : d.1 ≤ a*period n b) (slots : d.2 ≤ c*b) :
    Tiny.radix d ^ 6 ≤ constant a c * Time.width n := by
  have bd := period_large n hb
  have pos := hb.trans_le bd
  have small : Tiny.radix d ≤ (a+c+2)*period n b := by
    unfold Tiny.radix
    rw [Nat.add_mul,Nat.add_mul]
    have := slots.trans (Nat.mul_le_mul_left c bd)
    omega
  refine (Nat.pow_le_pow_left small 6).trans ?_
  rw [mul_pow,constant,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (period_six hn hb cut)

theorem exponent {r M w : ℕ} (h : r^6 ≤ M*w) :
    24*r^4 ≤ 24*(48*M)^4 + w/2 := by
  rcases Nat.le_total r (48*M) with small|big
  · exact (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left small _)).trans (Nat.le_add_right _ _)
  have two : 48*M ≤ r^2 := big.trans (Nat.le_self_pow (by decide) _)
  by_cases hm : M = 0
  · rw [hm,zero_mul] at h
    have := (Nat.le_self_pow (by decide : (6:ℕ) ≠ 0) r).trans h
    simp [Nat.eq_zero_of_le_zero this]
  have mul := Nat.mul_le_mul_right (r^4) two
  rw [← pow_add] at mul
  have mul := mul.trans h
  rw [Nat.mul_comm 48 M,Nat.mul_assoc] at mul
  have le := Nat.le_of_mul_le_mul_left mul (Nat.pos_of_ne_zero hm)
  omega

end GMP.Near.Scale
