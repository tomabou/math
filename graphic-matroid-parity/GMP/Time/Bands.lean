import GMP.Time.Short

/-!
# Dyadic bands at the square-root threshold

The fourth regime uses the literal integer cap n / ℓ². Its band is
the base-four logarithm of this integer. Here the bit widths use
the exact ceilings in the search and list constructions.
-/

namespace GMP.Time

noncomputable section

/-- Integer cap in the range just below the square root. -/
def nearCap (n ℓ : ℕ) : ℕ := n / ℓ^2

/-- The auxiliary size B, which is positive even for an empty table. -/
def size (n ℓ : ℕ) : ℕ := nearCap n ℓ + 2

/-- Number of the dyadic band containing the length. -/
def band (n ℓ : ℕ) : ℕ := Nat.log 4 (nearCap n ℓ)

/-- Test for the packed implementation. -/
def packed (n ℓ : ℕ) : Prop := size n ℓ ^ 10000 ≤ width n

/-- Double-logarithmic factor appearing in Q1'. -/
def levels (n ℓ : ℕ) : ℕ := 1 + Nat.clog 2 (width n) + Nat.clog 2 (size n ℓ)

variable {n ℓ j : ℕ}

theorem nearCap_pos (hℓ : 0 < ℓ) (hX : (ℓ : ℝ) ≤ Real.sqrt n) :
    0 < nearCap n ℓ := by
  have hsq : (ℓ : ℝ)^2 ≤ n := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hX
  have h : ℓ^2 ≤ n := by exact_mod_cast hsq
  exact Nat.div_pos h (by positivity)

theorem band_pow_le (hℓ : 0 < ℓ) (hX : (ℓ : ℝ) ≤ Real.sqrt n)
    (hj : band n ℓ = j) : 4^j ≤ nearCap n ℓ := by
  rw [← hj]
  exact Nat.pow_log_le_self 4 (nearCap_pos hℓ hX).ne'

theorem band_pow_lt (hj : band n ℓ = j) : nearCap n ℓ < 4^(j+1) := by
  rw [← hj]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) _

theorem two_pow_sq (j : ℕ) : ((2 : ℝ)^j)^2 = 4^j := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem band_upper (hℓ : 0 < ℓ) (hX : (ℓ : ℝ) ≤ Real.sqrt n)
    (hj : band n ℓ = j) : (ℓ : ℝ) ≤ Real.sqrt n / 2^j := by
  have h : 4^j * ℓ^2 ≤ n :=
    (Nat.mul_le_mul_right _ (band_pow_le hℓ hX hj)).trans (Nat.div_mul_le_self _ _)
  rw [le_div_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, two_pow_sq, mul_comm]
  exact_mod_cast h

theorem band_lower (hℓ : 0 < ℓ) (hj : band n ℓ = j) :
    Real.sqrt n / 2^(j+1) < (ℓ : ℝ) := by
  have h : n < 4^(j+1) * ℓ^2 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < ℓ^2)).mp (band_pow_lt hj)
  rw [div_lt_iff₀ (by positivity), Real.sqrt_lt (by positivity) (by positivity),
    mul_pow, two_pow_sq, mul_comm]
  exact_mod_cast h

/-- Consequence of the lower cutoff ℓ ≥ n^(999/2000). -/
theorem nearCap_bound (hn : 0 < n) (hA : scale n cutoff ≤ (ℓ : ℝ)) :
    (nearCap n ℓ : ℝ) ≤ scale n (1/1000) := by
  have hp := scale_pos hn cutoff
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ ≤ (nearCap n ℓ : ℝ) * (ℓ : ℝ)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le hA 2) (Nat.cast_nonneg _)
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n (ℓ^2)
    _ = _ := by rw [scale_pow, scale_mul hn, show (1:ℝ)/1000 + cutoff * ↑(2:ℕ) = 1
      by norm_num [cutoff], scale_one]

theorem size_bound (hn : 0 < n) (hA : scale n cutoff ≤ (ℓ : ℝ)) :
    (size n ℓ : ℝ) ≤ 3 * scale n (1/1000) := by
  unfold size
  push_cast
  linarith only [nearCap_bound hn hA, scale_ge_one hn (by norm_num : (0:ℝ) ≤ 1/1000)]

/-- Uniform bound for the additive term inside the soft O in Q1'. -/
theorem small_overhead (hn : 0 < n) (hA : scale n cutoff ≤ (ℓ : ℝ))
    (hX : (ℓ : ℝ) ≤ Real.sqrt n) :
    (ℓ : ℝ) * (size n ℓ : ℝ)^140 + scale n (4/5) ≤
      (3^140 + 1) * scale n (4/5) := by
  rw [← scale_sqrt] at hX
  have hb := size_bound hn hA
  have hs := scale_nonneg n (1/2)
  calc
    _ ≤ scale n (1/2) * (3 * scale n (1/1000))^140 + scale n (4/5) := by
      exact add_le_add_left (mul_le_mul hX (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _)
        (by positivity) hs) _
    _ = 3^140 * scale n (1/2 + 1/1000 * ↑(140:ℕ)) + scale n (4/5) := by
      rw [mul_pow, scale_pow, ← scale_mul hn]
      ring
    _ ≤ 3^140 * scale n (4/5) + scale n (4/5) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left (scale_mono hn (by norm_num))
        (by positivity)) _
    _ = _ := by ring

theorem size_le_pow (hj : band n ℓ = j) : size n ℓ ≤ 2^(2*j+3) := by
  have h := band_pow_lt hj
  have hp : 0 < 4^(j+1) := by positivity
  have he : 2^(2*j+3) = 2 * 4^(j+1) := by
    rw [show 2*j+3 = 1+2*(j+1) by omega, pow_add, pow_mul]
    norm_num
  rw [he]
  unfold size
  omega

private theorem raise_bound {x y e : ℕ} (h : x ≤ y^e) (k : ℕ) : x^k ≤ y^(e*k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left h k

/-- Whenever the packed case does not apply, both ceiling logs are
bounded by constants times the band index plus one. -/
theorem levels_le (hj : band n ℓ = j) (h : ¬packed n ℓ) :
    levels n ℓ ≤ 30004 * (j+1) := by
  have hB := size_le_pow hj
  have hw : width n ≤ size n ℓ ^ 10000 := le_of_not_ge h
  have hww := hw.trans (raise_bound hB 10000)
  have hs := Nat.clog_le_of_le_pow hww
  have hb := Nat.clog_le_of_le_pow hB
  unfold levels
  omega

end

end GMP.Time
