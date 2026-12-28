import GMP.Simplified.Rate

/-!
# The linear cost outside the simplified problem

Both dimension bounds apply to the very same call. The original
bound uses the public wrapper theorem. The sharper estimate keeps
the new dimensions in its only recursive cost term.
-/

namespace GMP.Simplified

open Reduction.ArrayCode

variable {p : GMP.Solver} {C : ℝ} {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem inner (nn : 0 ≤ C) (valid : Reduced p C) :
    (reducedTime G p : ℝ) ≤ C * (2 / Real.log 2) * price G := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 ≤ price G := le_trans (by positivity) (linear_le G)
  rw [reducedTime]
  split
  · rw [Nat.cast_zero]
    positivity
  next ne =>
    have hk := Nat.pos_of_ne_zero ne
    have hn := G.active_pos hk
    have solved := valid _ _ hn hk G.active_le_four G.retained_le_fourth G.pack.reduced
    rw [mul_assoc]
    exact solved.2.trans (mul_le_mul_of_nonneg_left
      ((Time.core_le_target hn _).trans (mul_le_mul_of_nonneg_left
        (reduced_le G) (by positivity))) nn)

theorem outer (nn : 0 ≤ C) (valid : Reduced p C) :
    (((publicSolver p).run (encode G)).2 : ℝ) ≤
      (636+C*(2/Real.log 2))*price G := by
  obtain ⟨_,cost⟩ := publicSolver_spec G p (fun hk => (valid _ _ (G.active_pos hk) hk
    G.active_le_four G.retained_le_fourth G.pack.reduced).1)
  refine le_trans (Nat.cast_le.mpr cost) ?_
  rw [add_mul,Nat.cast_add]
  apply add_le_add _ (inner G nn valid)
  push_cast
  linarith only [linear_le G,Nat.cast_nonneg (α := ℝ) n]

theorem wrapped (nn : 0 ≤ C) (valid : Reduced p C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
      let r := (publicSolver p).run (encode G)
      r.1.size = m ∧ G.Maximum (decode m r.1) ∧ (r.2 : ℝ) ≤ D * rate G := by
  obtain ⟨B,pos,all⟩ := (solves_iff _).mp (publicSolver_solves p nn valid)
  let A := 636+C*(2/Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A+B,add_nonneg ha pos,?_⟩
  intro n m G
  obtain ⟨size,best,cost⟩ := all n m G
  refine ⟨size,best,?_⟩
  have one := one_le G
  rw [rate,le_min_iff] at one
  by_cases cmp : allowance n m ≤ price G
  · rw [rate,min_eq_left cmp]
    exact cost.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
      (zero_le_one.trans one.1))
  rw [rate,min_eq_right (le_of_not_ge cmp)]
  exact (outer G nn valid).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pos)
    (zero_le_one.trans one.2))

end GMP.Simplified
