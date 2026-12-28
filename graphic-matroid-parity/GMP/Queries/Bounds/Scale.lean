import GMP.Queries.Bounds.Poly
import GMP.Time.Units

/-! # From the integer branch factor to the two real powers -/

namespace GMP.Queries.Bounds

open GMP.Time Levels

noncomputable section
variable {n m ℓ p d k : ℕ}

private theorem two_four (k n : ℕ) : (2:ℕ)^k*(4^k*n) = 8^k*n := by
  rw [←mul_assoc,←mul_pow,show (2:ℕ)*4 = 8 from rfl]

theorem ratio_nat (hn : 0 < n) :
    (2^stride (width n) : ℕ)^4096 ≤ 8^4096*n := by
  have w : 2^width n ≤ 2*(2*n) := rounded (show 0 < 2*n by omega)
  have step : stride (width n)*4096 ≤ 4096 + width n := by unfold stride; omega
  have b : 4 ≤ (4:ℕ)^4096 := by
    calc
      _ = 4^1 := by rw [pow_one]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by decide)
  calc
    _ = 2^(stride (width n)*4096) := (pow_mul _ _ _).symm
    _ ≤ 2^(4096 + width n) := Nat.pow_le_pow_right (by decide) step
    _ = 2^4096 * 2^width n := pow_add _ _ _
    _ ≤ 2^4096 * (4^4096 * n) := Nat.mul_le_mul_left _ (w.trans
      ((show 2*(2*n) = 4*n by omega).le.trans (Nat.mul_le_mul_right _ b)))
    _ = 8^4096*n := two_four _ _

theorem ratio (hn : 0 < n) : ((t n m ℓ p).A : ℝ) ≤ 8*scale n (1/4096) := by
  have z := scale_nonneg n (1/4096)
  apply le_of_pow_le_pow_left₀ (n := 4096) (by decide) (by positivity)
  rw [mul_pow,scale_pow,show (1:ℝ)/4096*(4096:ℕ) = 1 by norm_num,scale_one]
  change ((2^stride (width n) : ℕ) : ℝ)^4096 ≤ _
  exact_mod_cast ratio_nat hn

theorem power (hn : 0 < n) : ((t n m ℓ p).A : ℝ)^21 ≤ 8^21*scale n (1/64) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (ratio (m := m) (ℓ := ℓ) (p := p) hn) 21
  rw [mul_pow,scale_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (scale_mono hn (by norm_num)) (by positivity))

theorem logs (hn : 0 < n) (d : ℕ) :
    (((width n + 2)^d : ℕ) : ℝ) ≤ 3^d * W n ^ d := by
  rw [←mul_pow,Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  rw [Nat.cast_add,Nat.cast_ofNat]
  change W n + 2 ≤ _
  linarith only [W_one hn]

theorem paid {C x y : ℝ} (hn : 0 < n) (a : 0 ≤ C) (b : 0 ≤ x)
    (u : (k : ℝ) ≤ C*x) (s : 0 ≤ y) (d : ℕ) :
    ((k*(width n+2)^d : ℕ) : ℝ) ≤ C*3^d * (y+x*W n^d) := by
  rw [Nat.cast_mul]
  have h := mul_le_mul u (logs hn d) (Nat.cast_nonneg _) (mul_nonneg a b)
  exact h.trans (by
    rw [show C*x*(3^d*W n^d) = C*3^d*(x*W n^d) by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left s) (by positivity))

theorem search_nonneg (n m ℓ : ℕ) : 0 ≤ search n m ℓ := by
  have := scale_nonneg n (1/4)
  have := W_nonneg n
  unfold search
  positivity

end
end GMP.Queries.Bounds
