import FastLDMI.TimeSplit.Panel

/-!
# Panel cost

The long dimension n need not dominate the panel width s. This matters
when the supported coordinate is on the side opposite the next reads.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
variable {ε C : ℝ} {s k u N : ℕ}

theorem square_run (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n : ℕ) (h : 0 < s) (f : s ≤ N) (cover : s ≤ u^4) :
    time d K n s s ≤ fee C ε N * (n+s) * (s*u) := by
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cover; omega
  have bound : Bank.roof s s ε ≤ (s:ℝ)^ε * s * ((s*u : ℕ):ℝ) := by
    push_cast
    exact roof_wide h cover le_rfl _
  have w : width s s = s := by simp [width]; omega
  refine estimate_with K (Nat.le_add_right _ _) (by rw [w]; omega)
    (by rw [w]; exact Nat.le_mul_of_pos_right _ pu) ?_
  rw [w]
  exact tile_cost g e h f le_rfl le_rfl K bound

theorem partial_cost (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n : ℕ) (h : 0 < s) (f : s ≤ N) (cover : s ≤ u^4) :
    partialCost d K n s + 3 ≤ (fee C ε N + 64) * (n+s) * (s*u) := by
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cover; omega
  have b := square_run g e K n h f cover
  have t : 1 + cutColsTime n s + 1 + cutTime s s + 1 + 3 ≤ 64*(n+s)*s := by
    simp only [cutColsTime,cutTime,loopCost]
    nlinarith
  have r : 64*(n+s)*s ≤ 64*(n+s)*(s*u) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ pu)
  unfold partialCost
  rw [Nat.add_mul (fee ..),Nat.add_mul]
  omega

theorem blocks_le (k s : ℕ) : blocks k s * s ≤ k+s := by
  simp only [blocks,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem panel_cost (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n k : ℕ) (h : 0 < s) (f : s ≤ N) (cover : s ≤ u^4) :
    panelCost d K n k s ≤ (fee C ε N + 128) * (n+s) * (k+s) * u := by
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cover; omega
  have a := Nat.mul_le_mul_left (blocks k s) (partial_cost g e K n h f cover)
  have b := Nat.mul_le_mul_right ((fee C ε N + 64)*(n+s)*u) (blocks_le k s)
  have t : 9 + loopCost n (loopCost s (loopCost (blocks k s) 6)) ≤ 64*(n+s)*(k+s) := by
    have r := Nat.mul_le_mul_left n (blocks_le k s)
    unfold loopCost
    nlinarith
  have r := Nat.le_mul_of_pos_right (64*(n+s)*(k+s)) pu
  change 5 + (3 + blocks k s*(partialCost d K n s + 3)) + 1 +
    loopCost n (loopCost s (loopCost (blocks k s) 6)) ≤ _
  nlinarith

end
end FastLDMI.TimeSplit
