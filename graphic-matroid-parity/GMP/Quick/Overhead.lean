import GMP.Quick.Scale

/-! # A common prepayment for auxiliary near tables -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels GMP.Queries GMP.Time
variable {k ℓ e C : ℕ}


def overhead (e n ℓ : ℕ) :=
  (Time.width n+1)^e * Thick.radix n * (ℓ * Time.size n ℓ ^ 140)

attribute [local irreducible] overhead

theorem total (e : ℕ) : ∃ C : ℕ, ∀ n ℓ : ℕ, 0 < n → scale n cutoff ≤ (ℓ:ℝ) →
    (ℓ:ℝ) ≤ Real.sqrt n → overhead e n ℓ ≤ C*n := by
  obtain ⟨D,nn,growth⟩ := polylog e
  let v : ℝ := D*8*(3^140+1)
  obtain ⟨C,big⟩ := exists_nat_ge v
  refine ⟨C,?_⟩
  intro n ℓ hn lo hi
  have u := Time.small_overhead hn lo hi
  have head := scale_nonneg n (4/5)
  have low := scale_nonneg n (1/16)
  have rad := scale_nonneg n (1/8)
  have tail : ((ℓ * Time.size n ℓ ^ 140 : ℕ):ℝ) ≤
      (3^140+1) * scale n (4/5) := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact (le_add_of_nonneg_right head).trans u
  have bound := mul_le_mul (mul_le_mul (growth n hn) (radix_bound hn)
    (Nat.cast_nonneg _) (by positivity)) tail (Nat.cast_nonneg _) (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  unfold overhead
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul C]
  calc
    _ ≤ D*scale n (1/16)*(8*scale n (1/8))*((3^140+1)*scale n (4/5)) := bound
    _ = v * (scale n (1/16)*scale n (1/8)*scale n (4/5)) := by unfold v; ring
    _ ≤ C*(n:ℝ) := by
      rw [scale_mul hn,scale_mul hn]
      exact mul_le_mul big (scale_le_self hn (by norm_num)) (scale_nonneg _ _) (by positivity)

theorem dense (e : ℕ) : ∃ C : ℕ, ∀ {n m k}, Budget.Shape n m k →
    scale n cutoff < ((2*k+1 : ℕ):ℝ) → overhead e n (2*k+1) ≤ C*m := by
  obtain ⟨C,enough⟩ := total e
  refine ⟨C*4,?_⟩
  intro n m k sh lo
  rw [Nat.mul_assoc]
  exact (enough n (2*k+1) sh.vertices lo.le (Outer.below_sqrt sh.short)).trans
    (Nat.mul_le_mul_left _ sh.dense)

end GMP.Tour.Quick
