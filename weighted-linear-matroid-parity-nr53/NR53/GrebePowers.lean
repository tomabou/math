import NR53.RecoverySides

/-! Superadditivity on nonnegative real powers, including zero support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Wedge Wedge.Recover Substitute Substitute.Pool
variable {V : Type} [Fintype V] {k : V → ℕ} {K u : ℕ} {s : ℝ}

def excess (s : ℝ) (u : ℕ) : ℝ := ((u-1 : ℕ):ℝ)^s

theorem excess_nn (s : ℝ) (u : ℕ) : 0 ≤ excess s u := by unfold excess; positivity

theorem excess_zero (h : 1 ≤ s) : excess s 0 = 0 := by
  simp [excess,Real.zero_rpow (by linarith : s ≠ 0)]

theorem linear_total (h : 1 ≤ s) (K : ℕ) : (K:ℝ)*(K:ℝ)^(s-1) = (K:ℝ)^s := by
  conv_rhs => rw [show s = 1 + (s-1) by ring]
  rw [Real.rpow_add_of_nonneg (by positivity) zero_le_one (by linarith),Real.rpow_one]

theorem from_total (h : 1 ≤ s) (a : u ≤ K) :
    (u:ℝ)^s ≤ u * (K:ℝ)^(s-1) := by
  rw [← linear_total h]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast a) (by linarith)) (by positivity)

/-! W.11 at one node. Subtracting one from each support size avoids repeated charges along a unary path. -/
theorem count_children (c : ∑ i, k i = K) (p : ∀ i, 0 < k i)
    (a : 0 < Fintype.card V) :
    Fintype.card V - 1 + ∑ i, (k i-1) = K-1 := by
  have b (i : V) : k i-1+1 = k i := by have := p i; omega
  have m := congrArg (fun z : V → ℕ => ∑ i, z i) (funext b)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ,c] at m
  omega

theorem excess_forest (h : 1 ≤ s) (c : ∑ i, k i = K) (p : ∀ i, 0 < k i)
    (a : 0 < Fintype.card V) :
    excess s (Fintype.card V) + ∑ i, excess s (k i) ≤ excess s K := by
  have b := count_children c p a
  have q (i : V) : k i - 1 ≤ K-1 := by
    have u := single_le_sum (s:=univ) (f:=fun j => k j - 1) (fun i _ => Nat.zero_le _)
      (mem_univ i)
    omega
  unfold excess
  apply (add_le_add (from_total h (show Fintype.card V - 1 ≤ K - 1 by omega))
    (sum_le_sum (fun i _ => from_total h (q i)))).trans
  rw [← sum_mul,← add_mul,← Nat.cast_sum,← Nat.cast_add,b,linear_total h]

end NR53.Recovery
