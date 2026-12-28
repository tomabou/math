import GMP.Policy
import GMP.Time.Bands

/-!
# Correct rounding of the four table regimes

The integer tests in `GMP.Policy` are proved equivalent to the real
thresholds and floors in the cost argument. In particular, the bisection
routine does not require a real-power operation in the program.
-/

namespace GMP.Policy

open GMP.Time

variable {n ℓ a b u : ℕ} {p : ℝ}

theorem power_test (hb : b ≠ 0) :
    ℓ^b ≤ n^a ↔ (ℓ : ℝ) ≤ scale n ((a : ℝ) / b) := by
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg ℓ) (scale_nonneg n _) hb, scale_pow,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb)]
  unfold scale
  rw [Real.rpow_natCast]
  norm_cast

theorem first_test : ℓ^8 ≤ n ↔ (ℓ : ℝ) ≤ scale n (1/8) := by
  simpa using (power_test (n := n) (ℓ := ℓ) (a := 1) (b := 8) (by decide))

theorem second_test : ℓ^13 ≤ n^3 ↔ (ℓ : ℝ) ≤ scale n (3/13) := by
  simpa only [Nat.cast_ofNat] using
    (power_test (n := n) (ℓ := ℓ) (a := 3) (b := 13) (by decide))

theorem third_test : ℓ^2000 ≤ n^999 ↔ (ℓ : ℝ) ≤ scale n cutoff := by
  simpa only [Nat.cast_ofNat, cutoff] using
    (power_test (n := n) (ℓ := ℓ) (a := 999) (b := 2000) (by decide))

theorem packed_test : packed n ℓ = true ↔ Time.packed n ℓ := by
  simp only [packed, decide_eq_true_eq, Time.packed, size, nearCap, width]

theorem quota_power (n ℓ : ℕ) (hp : p * (u : ℝ) = 64) :
    quota n ℓ p ^ u = (n : ℝ)^63 / (ℓ : ℝ)^64 := by
  unfold quota
  rw [← Real.rpow_mul_natCast (div_nonneg (scale_nonneg _ _) (Nat.cast_nonneg _)), hp,
    show (64:ℝ) = ((64:ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, scale_pow,
    show (63:ℝ)/((64:ℕ):ℝ) * ((64:ℕ) : ℝ) = ((63:ℕ) : ℝ) by norm_num]
  exact congrArg (fun x => x / (ℓ : ℝ)^64) (Real.rpow_natCast _ _)

theorem integer_quota (hℓ : 0 < ℓ) (hu : u ≠ 0) (hp : p * (u : ℝ) = 64)
    (z : ℕ) : z^u * ℓ^64 ≤ n^63 ↔ z ≤ Time.cap n ℓ p := by
  rw [Time.cap, Nat.le_floor_iff (quota_nonneg _ _ _),
    ← pow_le_pow_iff_left₀ (Nat.cast_nonneg z) (quota_nonneg _ _ _) hu,
    quota_power _ _ hp, le_div_iff₀ (by positivity : (0:ℝ) < ℓ^64)]
  norm_cast

theorem quota_le_vertices (hn : 0 < n) (hℓ : 0 < ℓ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Time.cap n ℓ p ≤ n := by
  apply Nat.floor_le_of_le
  have hli : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ from hℓ)
  have hb : scale n (63/64) / ℓ ≤ n :=
    (div_le_self (scale_nonneg _ _) hli).trans (scale_le_self hn (by norm_num))
  exact (Real.rpow_le_rpow (div_nonneg (scale_nonneg _ _) (Nat.cast_nonneg _)) hb hp).trans
    (scale_le_self hn hp')

theorem normalized_limit (hn : 0 < n) (hℓ : 0 < ℓ) (hX : (ℓ : ℝ) ≤ scale n (1/2))
    (hu : u ≠ 0) (hp : 0 ≤ p) (hp' : p ≤ 1) (hpu : p * (u : ℝ) = 64) :
    max 1 (rounded n ℓ u) = Time.cap n ℓ p := by
  rw [rounded_eq (quota_le_vertices hn hℓ hp hp') (integer_quota hℓ hu hpu)]
  exact max_eq_right (Time.cap_pos hn hℓ hp hX)

theorem h1 (hn : 0 < n) (h : (ℓ : ℝ) ≤ scale n (1/8)) :
    factor n ℓ = ℓ ∧ limit n ℓ = n+1 := by
  have ha := first_test.mpr h
  have hb := second_test.mpr (h.trans (scale_mono hn (by norm_num)))
  simp only [factor, limit, ha, hb, ite_true, and_self]

theorem j2 (hn : 0 < n) (hℓ : 0 < ℓ)
    (ha : scale n (1/8) < (ℓ : ℝ)) (hb : (ℓ : ℝ) ≤ scale n (3/13)) :
    factor n ℓ = ℓ ∧ limit n ℓ = Time.cap n ℓ (1/2) := by
  have h1 := mt first_test.mp ha.not_ge
  have h2 := second_test.mpr hb
  have hx := hb.trans (scale_mono hn (show (3:ℝ)/13 ≤ 1/2 by norm_num))
  simp only [factor, limit, h1, h2, ite_false, ite_true, true_and]
  exact normalized_limit hn hℓ hx (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem j3 (hn : 0 < n) (hℓ : 0 < ℓ)
    (ha : scale n (3/13) < (ℓ : ℝ)) (hb : (ℓ : ℝ) ≤ scale n cutoff) :
    factor n ℓ = 1 ∧ limit n ℓ = Time.cap n ℓ (2/5) := by
  have h1 := mt first_test.mp ((scale_mono hn (show (1:ℝ)/8 ≤ 3/13 by norm_num)).trans_lt ha).not_ge
  have h2 := mt second_test.mp ha.not_ge
  have h3 := third_test.mpr hb
  have hx := hb.trans (scale_mono hn (show cutoff ≤ 1/2 by norm_num [cutoff]))
  simp only [factor, limit, h1, h2, h3, ite_false, ite_true, true_and]
  exact normalized_limit hn hℓ hx (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem near (hn : 0 < n) (hℓ : 0 < ℓ)
    (ha : scale n cutoff < (ℓ : ℝ)) (hb : (ℓ : ℝ) ≤ Real.sqrt n) :
    factor n ℓ = 1 ∧ limit n ℓ = nearCap n ℓ := by
  have h1 := mt first_test.mp
    ((scale_mono hn (show (1:ℝ)/8 ≤ cutoff by norm_num [cutoff])).trans_lt ha).not_ge
  have h2 := mt second_test.mp
    ((scale_mono hn (show (3:ℝ)/13 ≤ cutoff by norm_num [cutoff])).trans_lt ha).not_ge
  have h3 := mt third_test.mp ha.not_ge
  simp only [factor, limit, h1, h2, h3, ite_false, true_and]
  exact max_eq_right (nearCap_pos hℓ hb)

end GMP.Policy
