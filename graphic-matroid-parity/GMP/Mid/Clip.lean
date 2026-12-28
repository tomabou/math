import GMP.Queries.Bounds.Regimes

/-! # Clipping the number of stored dates can only decrease the volume bound -/

namespace GMP.Queries.Bounds

open GMP.Time Levels
variable {n m ℓ k : ℕ}

theorem clipped_cost (h : Input n m ℓ (k+1)) (v : Kind) (a : v ≠ .short)
    (r q : ℝ) (le : k ≤ cap n ℓ r) (pos : 0 ≤ q)
    (size : ((t n m ℓ (k+1)).volume v : ℝ) ≤ 64 * (k:ℝ)^q) (d : ℕ) :
    ((total n m ℓ (k+1) v * (width n+2)^d : ℕ) : ℝ) ≤
      (64*8^21)*3^d * jUnit n m d ℓ r q := by
  have z := scale_nonneg n (1/64)
  have z' := scale_nonneg n (1/4096)
  apply paid h.vertices (by positivity) (by positivity) _ (search_nonneg n m ℓ)
  let s := t n m ℓ (k+1)
  have minor : s.factor v = 1 := by cases v <;> first | rfl | contradiction
  have first : (m:ℝ)*s.A ≤ 64*8^21*(m*scale n (1/4096)) := by
    refine (mul_le_mul_of_nonneg_left (ratio h.vertices) (Nat.cast_nonneg m)).trans ?_
    rw [←mul_assoc,mul_comm (m:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have second : (ℓ:ℝ)*(s.A:ℝ)^21*s.volume v ≤
      64*8^21 * (scale n (1/64)*ℓ*(cap n ℓ r : ℝ)^q) := by
    have top := mul_le_mul_of_nonneg_left
      (power (m := m) (p := k+1) (ℓ := ℓ) h.vertices) (Nat.cast_nonneg ℓ)
    have bound := size.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) pos) (by norm_num))
    exact (mul_le_mul top bound (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  change ((m*s.A*s.factor v + ℓ*s.A^21*s.volume v : ℕ) : ℝ) ≤ _
  rw [minor,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_add]
  exact add_le_add first second


theorem clipped_upper (h : Input n m ℓ (k+1)) (hk : 0 < k)
    (le : k ≤ cap n ℓ (2/5)) (d : ℕ) :
    ((total n m ℓ (k+1) .upper * (width n+2)^d : ℕ) : ℝ) ≤
      (64*8^21)*3^d * jUnit n m d ℓ (2/5) (5/2) :=
  clipped_cost h .upper (by decide) _ _ le (by norm_num) (volume_upper _ _ _ hk) d

end GMP.Queries.Bounds
