import GMP.Queries.Bounds.Volume

/-! # Embedding the actual integer costs in the common phase estimates -/

namespace GMP.Queries.Bounds

open GMP.Time Levels

noncomputable section
variable {n m ℓ p d k : ℕ}

theorem short_cost (h : Input n m ℓ (n/ℓ+1)) (d : ℕ) :
    ((total n m ℓ (n/ℓ+1) .short * (width n+2)^d : ℕ) : ℝ) ≤
      (17*8^21)*3^d * hUnit n m d ℓ := by
  have z := scale_nonneg n (1/64)
  apply paid h.vertices (by positivity) (by positivity) _ (search_nonneg n m ℓ)
  calc
    _ ≤ ((17*m*ℓ*(t n m ℓ (n/ℓ+1)).A^21 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (volume_short h)
    _ = 17*(m:ℝ)*ℓ*((t n m ℓ (n/ℓ+1)).A:ℝ)^21 := by push_cast; rfl
    _ ≤ 17*(m:ℝ)*ℓ*(8^21*scale n (1/64)) :=
      mul_le_mul_of_nonneg_left (power h.vertices) (by positivity)
    _ = _ := by ring

theorem middle_cost (h : Input n m ℓ (k+1)) (v : Kind) (a : v ≠ .short)
    (r q : ℝ) (eq : k = cap n ℓ r)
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
    rw [←eq]
    exact (mul_le_mul top size (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  change ((m*s.A*s.factor v + ℓ*s.A^21*s.volume v : ℕ) : ℝ) ≤ _
  rw [minor,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_add]
  exact add_le_add first second

theorem pair_cost (h : Input n m ℓ (cap n ℓ (1/2)+1)) (hk : 0 < cap n ℓ (1/2)) (d : ℕ) :
    ((total n m ℓ (cap n ℓ (1/2)+1) .pair * (width n+2)^d : ℕ) : ℝ) ≤
      (64*8^21)*3^d * jUnit n m d ℓ (1/2) 2 :=
  middle_cost h .pair (by decide) _ _ rfl (volume_pair _ _ _ hk) d

theorem upper_cost (h : Input n m ℓ (cap n ℓ (2/5)+1)) (hk : 0 < cap n ℓ (2/5)) (d : ℕ) :
    ((total n m ℓ (cap n ℓ (2/5)+1) .upper * (width n+2)^d : ℕ) : ℝ) ≤
      (64*8^21)*3^d * jUnit n m d ℓ (2/5) (5/2) :=
  middle_cost h .upper (by decide) _ _ rfl (volume_upper _ _ _ hk) d

end
end GMP.Queries.Bounds
