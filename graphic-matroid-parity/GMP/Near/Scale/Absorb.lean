import GMP.Near.Scale.Period

/-!
# Cost of half-width tables

Any fixed power of the logarithmic width can accompany such
a table. The constant is uniform over all positive inputs.
-/

namespace GMP.Near.Scale

def half (n : ℕ) := 2^(Time.width n/2)

theorem half_squared {n : ℕ} (hn : 0 < n) : half n^2 ≤ 4*n := by
  rw [half,← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans (top hn)

theorem half_sqrt {n : ℕ} (hn : 0 < n) : (half n : ℝ) ≤ 2 * Real.sqrt n := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  norm_num
  exact_mod_cast half_squared hn

theorem scalar (p : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    Time.width n ^ p * half n ≤ C*n := by
  obtain ⟨A,pos,t⟩ := Time.absorb p (by norm_num : (0:ℝ) < 1/2)
  refine ⟨⌈A*2⌉₊,?_⟩
  intro n hn
  have price := t n hn
  rw [Time.scale_sqrt] at price
  have real : Time.W n ^ p * half n ≤ (⌈A*2⌉₊ : ℝ)*n := by
    calc
      _ ≤ A*Real.sqrt n * (2*Real.sqrt n) :=
        mul_le_mul price (half_sqrt hn) (by positivity) (by positivity)
      _ = A*2*n := by rw [mul_mul_mul_comm,Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  unfold Time.W at real
  exact_mod_cast real

theorem normalize (a b p : ℕ) :
    ∃ C : ℕ, ∀ n x y : ℕ, 0 < n → x ≤ a*Time.width n → y ≤ b*half n →
    x ^ p * y ≤ C*n := by
  obtain ⟨D,price⟩ := scalar p
  refine ⟨(a^p*b)*D,?_⟩
  intro n x y hn hx hy
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hx p) hy).trans ?_
  rw [mul_pow,mul_mul_mul_comm,Nat.mul_assoc (a^p*b) D]
  exact Nat.mul_le_mul_left _ (price _ hn)

end GMP.Near.Scale
