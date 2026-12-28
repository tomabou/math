import GMP.Time.Charges

/-!
# All lengths and the final unsuccessful search

No cutoff estimates are assumed here. The preceding modules bound the
count and cost in each of the five regimes. This file takes the finite
sum over lengths and proves a uniform bound in the reduced variables.
-/

namespace GMP.Time

noncomputable section

open Finset

namespace Contracts

variable {n m c : ℕ} {C : ℝ} {t : Trace n} (p : Contracts t m c C)

/-- Number of measured operations on the reduced instance. -/
def measured : ℕ := (∑ i ∈ Icc 1 n, p.steps i) + p.finalCheck

private theorem two_ranges {A : Finset ℕ} {u v : ℝ} (x : ℝ)
    (hL : ∀ B ⊆ A, (∀ i ∈ B, (i:ℝ) ≤ x) → p.cost B ≤ u)
    (hR : ∀ B ⊆ A, (∀ i ∈ B, x < (i:ℝ)) → p.cost B ≤ v) :
    p.cost A ≤ u + v := by
  let P := fun i : ℕ => (i:ℝ) ≤ x
  have hl := hL (A.filter P) (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
  have hr := hR (A.filter (fun i => ¬P i)) (filter_subset _ _)
    (fun i hi => lt_of_not_ge (mem_filter.mp hi).2)
  unfold cost at *
  rw [← sum_filter_add_sum_filter_not A P]
  exact add_le_add hl hr

theorem sum_all {A : Finset ℕ} (hC : 0 ≤ C) (hn : 0 < n) (hm : n ≤ 4*m)
    {Q : ℝ} (hQ : 0 ≤ Q) (hq : NearCoefficient c Q)
    (hpos : ∀ i ∈ A, 0 < i) :
    p.cost A ≤ 264 * C * shortScale n m c +
      (7 * C * Q * moment (c+1) + 13 * C) * core n m := by
  calc
    _ ≤ 40 * C * shortScale n m c +
        (112 * C * shortScale n m c +
        (112 * C * shortScale n m c +
        (7 * C * Q * moment (c+1) * core n m + 13 * C * core n m))) := by
      apply p.two_ranges (scale n (1/8))
      · exact fun _ hB => p.sum_h1 hC hn hm (fun i hi => hpos i (hB hi))
      intro B hB h₁
      have hB' := fun i hi => hpos i (hB hi)
      apply p.two_ranges (scale n (3/13))
      · exact fun _ hD => p.sum_j2 hC hn hm (fun i hi => hB' i (hD hi))
          (fun i hi => h₁ i (hD hi))
      intro D hD h₂
      have hD' := fun i hi => hB' i (hD hi)
      apply p.two_ranges (scale n cutoff)
      · exact fun _ hF => p.sum_j3 hC hn hm (fun i hi => hD' i (hF hi))
          (fun i hi => h₂ i (hF hi))
      intro F hF h₃
      have hF' := fun i hi => hD' i (hF hi)
      apply p.two_ranges (Real.sqrt n)
      · exact fun _ hG => p.sum_near hC hn hm hQ hq (fun i hi => hF' i (hG hi))
          (fun i hi => h₃ i (hG hi))
      · exact fun _ hG => p.sum_single hC hn hm (fun i hi => hF' i (hG hi))
    _ = _ := by ring

theorem measured_eq : (p.measured : ℝ) = p.cost (Icc 1 n) + p.finalCheck := by
  simp only [measured, cost, Nat.cast_add, Nat.cast_sum]

end Contracts

/-- Uniform bound for the whole reduced computation. There is one
constant for all numbers of vertices, all numbers of pairs, all traces
and all local bounds with the chosen logarithm exponent. -/
theorem reduced_bound (c : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ} {C : ℝ} {t : Trace n} (p : Contracts t m c C),
      0 ≤ C → 0 < n → n ≤ 4*m → (p.measured : ℝ) ≤ D * C * core n m := by
  obtain ⟨E,hE,he⟩ := shortScale_le c
  obtain ⟨Q,hQ,hq⟩ := qUnit_le c
  have hmu := moment_nonneg (c+1)
  refine ⟨264 * E + 7 * Q * moment (c+1) + 22, by positivity, ?_⟩
  intro n m C t p hC hn hm
  have hpos : ∀ i ∈ Icc 1 n, 0 < i := fun i hi => (mem_Icc.mp hi).1
  have hs := p.sum_all hC hn hm hQ hq hpos
  have hf := p.terminal.trans (mul_le_mul_of_nonneg_left (search_final hn hm) hC)
  have he' := mul_le_mul_of_nonneg_left (he (m := m) hn) hC
  rw [p.measured_eq]
  linarith only [hs, hf, he']

end

end GMP.Time
