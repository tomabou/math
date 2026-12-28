import GMP.Time.Units

/-!
# Explicit interface to the implementation lemmas

The schedule and the cost bound refer to the very same table lists.
A coefficient C and a logarithm exponent c are common to all inputs.
All charged counts are natural numbers. The search terms allow one
construction search and a verification search by increasing C.
-/

namespace GMP.Time

noncomputable section

open Finset

variable {n m c : ℕ} {C : ℝ}

/-- Hypotheses needed from the phase algorithms, stated before any
summation. The last search returning a miss is kept separate. In H1
the cap n+1 cannot be reached. -/
structure Contracts (t : Trace n) (m c : ℕ) (C : ℝ) where
  steps : ℕ → ℕ
  finalCheck : ℕ
  h1 : ∀ ℓ : ℕ, 0 < ℓ → (ℓ : ℝ) ≤ scale n (1/8) →
    Restart.Schedule ℓ (n+1) (t.tables ℓ) ∧
    (steps ℓ : ℝ) ≤ C * (t.tables ℓ).length * hUnit n m c ℓ
  j2 : ∀ ℓ : ℕ, 0 < ℓ → scale n (1/8) < (ℓ : ℝ) → (ℓ : ℝ) ≤ scale n (3/13) →
    Restart.Schedule ℓ (cap n ℓ (1/2)) (t.tables ℓ) ∧
    (steps ℓ : ℝ) ≤ C * (t.tables ℓ).length * jUnit n m c ℓ (1/2) 2
  j3 : ∀ ℓ : ℕ, 0 < ℓ → scale n (3/13) < (ℓ : ℝ) → (ℓ : ℝ) ≤ scale n cutoff →
    Restart.Schedule 1 (cap n ℓ (2/5)) (t.tables ℓ) ∧
    (steps ℓ : ℝ) ≤ C * (t.tables ℓ).length * jUnit n m c ℓ (2/5) (5/2)
  near : ∀ ℓ : ℕ, 0 < ℓ → scale n cutoff < (ℓ : ℝ) → (ℓ : ℝ) ≤ Real.sqrt n →
    Restart.Schedule 1 (nearCap n ℓ) (t.tables ℓ) ∧
    (steps ℓ : ℝ) ≤ C * (t.tables ℓ).length * qUnit n m c ℓ
  single : ∀ ℓ : ℕ, 0 < ℓ → Real.sqrt n < (ℓ : ℝ) →
    (steps ℓ : ℝ) ≤ C * t.wins ℓ * search n m ℓ
  terminal : (finalCheck : ℝ) ≤ C * search n m n

/-- The unsuccessful search needs no more than a linear number of
rounds. Its bound fits once into the final scale. -/
theorem search_final (hn : 0 < n) (hm : n ≤ 4*m) :
    search n m n ≤ 9 * core n m := by
  have hw := W_one hn
  have hmw : (m : ℝ) ≤ m * W n := le_mul_of_one_le_right (Nat.cast_nonneg _) hw
  have hmw0 := (Nat.cast_nonneg m).trans hmw
  have h1 : 1 + (n:ℝ) ≤ 8 * ((m : ℝ) * W n) := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    linarith only [hn', hmw, vertices_le_edges hm]
  have h2 := mul_le_mul h1 (quarter_le_sqrt hn) (scale_nonneg _ _)
    (by positivity : 0 ≤ 8 * ((m:ℝ) * W n))
  have h3 := le_mul_of_one_le_right hmw0 (sqrt_one hn)
  unfold search core
  linarith only [h2,h3]

namespace Trace

variable (t : Trace n) {A : Finset ℕ}

theorem long_wins (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i)
    (hX : ∀ i ∈ A, Real.sqrt n ≤ (i : ℝ)) :
    ∑ i ∈ A, (t.wins i : ℝ) ≤ Real.sqrt n := by
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  rw [← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact t.weighted_wins (Real.sqrt_nonneg _) hpos hX

/-- A U1 search at every successful length longer than the square root.
The sum of rounds uses the changing residual deficit. -/
theorem sum_long (hn : 0 < n) (hm : n ≤ 4*m) (hpos : ∀ i ∈ A, 0 < i)
    (hX : ∀ i ∈ A, Real.sqrt n ≤ (i : ℝ)) :
    ∑ i ∈ A, (t.wins i : ℝ) * search n m i ≤ 13 * core n m := by
  have hW := W_nonneg n
  have hcount := t.long_wins hn hpos hX
  have hlen := t.length_sum hn hpos
  have hnW : (n : ℝ) ≤ n * W n := le_mul_of_one_le_right (Nat.cast_nonneg _) (W_one hn)
  have hmw := mul_le_mul_of_nonneg_right (vertices_le_edges hm) hW
  have hr : (∑ i ∈ A, (t.wins i : ℝ)) + (∑ i ∈ A, (t.wins i : ℝ) * i) ≤
      12 * ((m : ℝ) * W n) := by
    linarith only [hcount, hlen, hnW, hmw, sqrt_le_vertices hn]
  calc
    _ = ((m:ℝ) * W n) * (∑ i ∈ A, (t.wins i : ℝ)) +
        ((∑ i ∈ A, (t.wins i : ℝ)) + (∑ i ∈ A, (t.wins i : ℝ) * i)) * scale n (1/4) := by
      rw [mul_sum, ← sum_add_distrib, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold search
      ring
    _ ≤ ((m:ℝ) * W n) * Real.sqrt n + 12 * ((m : ℝ) * W n) * Real.sqrt n :=
      add_le_add (mul_le_mul_of_nonneg_left hcount (by positivity))
        (mul_le_mul hr (quarter_le_sqrt hn) (scale_nonneg _ _) (by positivity))
    _ = _ := by unfold core; ring

end Trace

end

end GMP.Time
