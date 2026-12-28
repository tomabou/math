import GMP.Screen.Count

/-! # Reaching the elementary upper bound on the number of pairs -/

namespace GMP.Screen

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem optimum {J : Finset (Fin m)} (hf : G.Feasible J) (yes : full n m J.card = true) :
    G.Maximum J := by
  refine ⟨hf,?_⟩
  intro U hu
  by_contra! larger
  have hm : U.card ≤ m := by simpa using U.card_le_univ
  have ne : (Instance.positions U).Nonempty := by
    apply Finset.card_pos.mp
    rw [Instance.card_positions]
    omega
  have ht := G.card_lt_touched ne (G.independent_of_forest hu)
  have hn : (G.touched (Instance.positions U)).card ≤ n := by
    simpa using (G.touched (Instance.positions U)).card_le_univ
  rw [Instance.card_positions] at ht
  simp only [full,Bool.or_eq_true,decide_eq_true_eq] at yes
  omega

/-- Includes the final assignment and branch guard in both cases. -/
def overhead (n m : ℕ) := 32+10*n+105*m+28*m*Time.width n

noncomputable def factor : ℝ := 175 * (1 + 2 / Real.log 2)

theorem factor_ge : 175 ≤ factor := by
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold factor
  exact le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (by positivity))

theorem factor_nonneg : 0 ≤ factor := le_trans (by norm_num) factor_ge

theorem covered :
    ∀ (_ : Instance (Fin n) (Fin m)), (overhead n m : ℝ) ≤ factor * GMP.allowance n m := by
  intro H
  by_cases h : n = 0
  · subst n
    have e : m = 0 := by
      by_contra b
      exact Fin.elim0 (H.edge (⟨0,by omega⟩,false)).1
    subst m
    simp only [GMP.allowance,overhead,ite_true,Nat.mul_zero,zero_mul,Nat.add_zero,mul_one]
    exact le_trans (by norm_num : ((32 : ℕ) : ℝ) ≤ 175) factor_ge
  have hn := Nat.pos_of_ne_zero h
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ (m : ℝ) * Time.W n :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Time.W_one hn)
  rw [GMP.allowance_pos hn]
  unfold factor
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Time.setup_le_target hn m)
    (by norm_num : (0 : ℝ) ≤ 175))
  unfold overhead
  push_cast
  unfold Time.W at hm ⊢
  linarith only [one,hm,Nat.cast_nonneg (α := ℝ) m]

end GMP.Screen
