import FastLDMI.Sweep.Step

/-!
# The ordered pre-change row solver

The two subcomputations in a split are evaluated in chronological
order. At each depth their debits add exactly, including all exceptional
rows. This avoids a new factor for unbalanced support sizes.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

theorem leaf_bound (z : Regime d ε C H n u M) {S : Scheme K k n}
    (lo : 0 < k) (hi : k ≤ 1) (q : Fin k → Fin n) (X : Rect K k n) (j : ℕ) :
    Serial S q X (walk d H S q X).value ∧
      (walk d H S q X).cost ≤ (j+1) * blockRate C ε n * debit u M S := by
  rw [terminal hi]
  refine ⟨Serial.base _ _ _ hi,?_⟩
  rw [Nat.mul_assoc]
  exact (enough z S lo).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem scheduled (z : Regime d ε C H n u M) {S : Scheme K k n}
    (v : S.Good H) (lo : 0 < k) (cap : k ≤ n) (q : Fin k → Fin n)
    (X : Rect K k n) (j : ℕ) (height : k ≤ 2^j) :
    Serial S q X (walk d H S q X).value ∧
      (walk d H S q X).cost ≤ (j+1) * blockRate C ε n * debit u M S := by
  induction j generalizing k with
  | zero => exact leaf_bound z lo (by simpa using height) q X _
  | succ j ih =>
    by_cases h : 1 < k
    · rw [pow_succ] at height
      have a : early k ≤ 2^j := by unfold early; omega
      have b : late k ≤ 2^j := by unfold late; omega
      have left := ih (v.restrict _ (before_inj k)) (early_pos h)
        ((early_lt h).le.trans cap) (q ∘ before k) (draw X (before k)) a
      let l := walk d H (S.restrict (before k)) (q ∘ before k) (draw X (before k))
      let next := draw X (after k) + crossed (S.restrict (before k)) l.value (q ∘ after k)
      have right := ih (v.restrict _ (after_inj k)) (late_pos h)
        ((late_lt h).le.trans cap) (q ∘ after k) next b
      rw [recursive z.bank.good v h]
      exact ⟨left.1.combine right.1,by
        have t := Nat.add_le_add (step_cost z v h cap q) (Nat.add_le_add left.2 right.2)
        rw [← Nat.mul_add,← debit_eq] at t
        dsimp only [l,next] at t ⊢
        rw [Nat.add_assoc]
        refine t.trans_eq ?_
        ring⟩
    · exact leaf_bound z lo (Nat.le_of_not_lt h) q X _

theorem ordered_solver (z : Regime d ε C H n u M) {S : Scheme K k n}
    (v : S.Good H) (cap : k ≤ n) (q : Fin k → Fin n) (X : Rect K k n) :
    Serial S q X (walk d H S q X).value ∧
      (walk d H S q X).cost ≤ (Scaling.bits n+1)*blockRate C ε n*debit u M S + 4 := by
  by_cases h : 0 < k
  · have t := scheduled z v h cap q X _ (cap.trans (Scaling.bits_cover n).le)
    exact ⟨t.1,t.2.trans (Nat.le_add_right ..)⟩
  · rw [terminal (by omega)]
    exact ⟨Serial.base _ _ _ (by omega),Nat.le_add_left ..⟩

end
end FastLDMI.Sweep
