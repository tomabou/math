import GMP.Queries.Bounds.Scale

/-! # Grid counts under the three cap rules -/

namespace GMP.Queries.Bounds

open GMP.Time Levels

noncomputable section
variable {n m ℓ p d k : ℕ}

theorem rounded_short {n ℓ : ℕ} (l : ℓ ≤ n) :
    extent (n/ℓ+1)*ℓ ≤ 4*n := by
  have r : extent (n/ℓ+1)*ℓ ≤ 2*(n/ℓ+1)*ℓ :=
    Nat.mul_le_mul_right ℓ (rounded (Nat.succ_pos (n/ℓ)))
  rw [Nat.mul_assoc 2,Nat.succ_mul (n/ℓ) ℓ] at r
  have c := Nat.div_mul_le_self n ℓ
  omega

theorem volume_short (h : Input n m ℓ (n/ℓ+1)) :
    total n m ℓ (n/ℓ+1) .short ≤ 17*m*ℓ*(t n m ℓ (n/ℓ+1)).A^21 := by
  let s := t n m ℓ (n/ℓ+1)
  have u : s.T*ℓ ≤ 16*m := (rounded_short h.short).trans (by have := h.dense; omega)
  have a : s.A ≤ s.A^21 := le_self_pow₀ s.posA (by decide)
  change m*s.A*ℓ + ℓ*s.A^21*(s.T*ℓ) ≤ 17*m*ℓ*s.A^21
  calc
    _ ≤ m*s.A^21*ℓ + ℓ*s.A^21*(16*m) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) (Nat.mul_le_mul_left _ u)
    _ = _ := by ring

theorem width_cap (n m ℓ : ℕ) (e : 0 < k) : (t n m ℓ (k+1)).T ≤ 4*k :=
  (rounded (Nat.succ_pos k)).trans (by omega)

theorem volume_pair (n m ℓ : ℕ) (e : 0 < k) :
    ((t n m ℓ (k+1)).volume .pair : ℝ) ≤ 64 * (k:ℝ)^(2:ℝ) := by
  have a := width_cap n m ℓ e
  have h : (t n m ℓ (k+1)).volume .pair ≤ 64*k^2 :=
    (Nat.mul_le_mul a a).trans (by
      rw [show 4*k*(4*k) = 16*k^2 by ring]; exact Nat.mul_le_mul_right _ (by decide))
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast h

theorem volume_upper (n m ℓ : ℕ) (e : 0 < k) :
    ((t n m ℓ (k+1)).volume .upper : ℝ) ≤ 64 * (k:ℝ)^((5:ℝ)/2) := by
  let s := t n m ℓ (k+1)
  have h : s.T ≤ 4*k := width_cap n m ℓ e
  have h' : (s.P : ℝ)^2 ≤ 8*(k:ℝ) := by
    exact_mod_cast (show s.P^2 ≤ 8*k by rw [sq]; have := s.upper; omega)
  have v : (s.P : ℝ) ≤ 4*Real.sqrt k := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h'.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have h1 : (s.T : ℝ) ≤ 4*k := by exact_mod_cast h
  have h2 : (k:ℝ)^((5:ℝ)/2) = (k:ℝ)^2 * Real.sqrt k := by
    rw [show (5:ℝ)/2 = (2:ℕ) + (1:ℝ)/2 by norm_num,
      Real.rpow_add (by positivity : (0:ℝ) < k),Real.rpow_natCast,Real.sqrt_eq_rpow]
  change ((s.T*s.T*s.P : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_mul,h2]
  exact (mul_le_mul (mul_self_le_mul_self (Nat.cast_nonneg _) h1) v
    (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

end
end GMP.Queries.Bounds
