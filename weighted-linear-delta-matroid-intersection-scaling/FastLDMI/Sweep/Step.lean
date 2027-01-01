import FastLDMI.Sweep.Walk
import FastLDMI.ScalingDigits

/-!
# Splitting an actual run and paying for the join
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

theorem terminal (h : k ≤ 1) (S : Scheme K k n) (q : Fin k → Fin n) (X : Rect K k n) :
    walk d H S q X = ⟨X,4⟩ := by
  rw [walk,dif_neg (Nat.not_lt.mpr h)]

theorem recursive (g : d.Good) {S : Scheme K k n} (v : S.Good H)
    (h : 1 < k) (q : Fin k → Fin n) (X : Rect K k n) :
    walk d H S q X =
      let l := walk d H (S.restrict (before k)) (q ∘ before k) (draw X (before k))
      let next := draw X (after k) + crossed (S.restrict (before k)) l.value (q ∘ after k)
      let r := walk d H (S.restrict (after k)) (q ∘ after k) next
      let y := crossCost d H (S.restrict (before k)) (q ∘ after k)
      ⟨stack l.value r.value,mergeCost k n + y + l.cost + r.cost⟩ := by
  rw [walk,dif_pos h]
  simp only [crop_eq,cross_eq g (v.restrict _ (before_inj k)),plus_eq,stack_eq]
  congr 1
  unfold mergeCost
  omega

theorem merge_cost (h : 1 < k) (a : 0 < n) : mergeCost k n ≤ 300*n*k := by
  have := early_late k
  have b : late k ≤ k := by omega
  unfold mergeCost cropCost rowCost loopCost
  nlinarith

def debit (u M : ℕ) (S : Scheme K k n) := k*u + M*S.exceptions

omit [Field K] in
theorem debit_eq (u M : ℕ) (S : Scheme K k n) :
    debit u M S = debit u M (S.restrict (before k)) + debit u M (S.restrict (after k)) := by
  simp only [debit]
  rw [S.split]
  have h := congrArg (· * u) (early_late k)
  dsimp only at h
  rw [Nat.add_mul] at h
  rw [Nat.mul_add]
  omega

def blockRate (C ε : ℝ) (n : ℕ) := (300+2*unit C ε n)*n

theorem step_cost (z : Regime d ε C H n u M) {S : Scheme K k n}
    (v : S.Good H) (h : 1 < k) (cap : k ≤ n) (q : Fin k → Fin n) :
    mergeCost k n + crossCost d H (S.restrict (before k)) (q ∘ after k) ≤
      blockRate C ε n * debit u M S := by
  have a := cross_cost z (v.restrict _ (before_inj k)) ((early_lt h).le.trans cap)
    ((late_lt h).le.trans cap) (q ∘ after k)
  have b := early_late k
  have q₁ : load u M (early k) (late k) (S.restrict (before k)).exceptions ≤ 2*debit u M S := by
    unfold load debit
    rw [S.split,Nat.add_comm (late k),b]
    nlinarith
  have q₂ : k ≤ debit u M S :=
    (Nat.le_mul_of_pos_right _ z.up).trans (Nat.le_add_right ..)
  have t := (merge_cost h z.positive).trans (Nat.mul_le_mul_left _ q₂)
  have r := a.trans (Nat.mul_le_mul_left _ q₁)
  unfold blockRate
  nlinarith

omit [Field K] in
theorem enough (z : Regime d ε C H n u M) (S : Scheme K k n) (h : 0 < k) :
    4 ≤ blockRate C ε n * debit u M S := by
  have e : 4 ≤ blockRate C ε n :=
    le_trans (show 4 ≤ 300+2*unit C ε n by omega) (Nat.le_mul_of_pos_right _ z.positive)
  exact e.trans (Nat.le_mul_of_pos_right _ ((Nat.mul_pos h z.up).trans_le (Nat.le_add_right ..)))

end
end FastLDMI.Sweep
