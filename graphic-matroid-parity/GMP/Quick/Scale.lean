import GMP.Quick.Fast
import GMP.Queries.Bounds.Scale
import GMP.Time.Bands

/-! # Charging the radix and the binary compositions -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels GMP.Queries GMP.Time
variable {k ℓ e C : ℕ}


theorem radix_bound (hn : 0 < n) : (Thick.radix n:ℝ) ≤ 8*scale n (1/8) := by
  have w : 2^Time.width n ≤ 2*(2*n) := Levels.rounded (show 0 < 2*n by omega)
  have le : Thick.radix n ^ 8 ≤ 8^8*n := by
    unfold Thick.radix
    rw [←pow_mul]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (Time.width n / 8 + 1)*8 ≤ Time.width n+8 by omega)).trans
    rw [pow_add]
    omega
  have z := scale_nonneg n (1/8)
  apply le_of_pow_le_pow_left₀ (n := 8) (by decide) (by positivity)
  rw [mul_pow,scale_pow,show (1:ℝ)/8*(8:ℕ) = 1 by norm_num,scale_one]
  exact_mod_cast le

theorem polylog (e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 0 < n →
      (((Time.width n+1)^e:ℕ):ℝ) ≤ C * scale n (1/16) := by
  obtain ⟨C,nn,bound⟩ := Time.absorb e (by norm_num : (0:ℝ) < 1/16)
  refine ⟨2^e*C,by positivity,?_⟩
  intro n hn
  have one := W_one hn
  have eq : ((Time.width n+1:ℕ):ℝ) ≤ 2*W n := by
    rw [Nat.cast_add,Nat.cast_one]
    change W n + 1 ≤ 2*W n
    linarith
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) eq e).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound n hn) (by positivity)

end GMP.Tour.Quick
