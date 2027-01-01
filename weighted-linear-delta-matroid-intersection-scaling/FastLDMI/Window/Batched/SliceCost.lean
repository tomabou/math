import FastLDMI.Window.Batched.Ranges

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}

theorem thin_clip (g : MM.Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n : ℕ) (h : 0 < b) (j : s = b*b) (f : s ≤ N) :
    time d K n b s ≤ TimeSplit.fee C ε N * (n+s) * (2*s) := by
  have u : b ≤ s := by rw [j]; exact Nat.le_mul_of_pos_left _ h
  have t : 0 < s := h.trans_le u
  have w : TimeSplit.width b s = s := by simp [TimeSplit.width,u]; omega
  have bound : MM.Bank.roof s b ε ≤ (s:ℝ)^ε * s * ((2*s : ℕ):ℝ) := by
    convert roof_thin t (M:=b) (by rw [j,pow_two]) b ε using 3
    push_cast
    rw [j,Nat.cast_mul]
    ring
  refine estimate_with K (Nat.le_add_right _ _) (by rw [w]; omega)
    (by rw [w]; omega) ?_
  rw [w]
  exact tile_cost g e t f u le_rfl K bound

theorem one_clip (g : MM.Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n : ℕ) (h : 0 < b) (j : s = b*b) (f : s ≤ N) :
    clipTime d K n b s + 3 ≤ (2*TimeSplit.fee C ε N + 64) * (n+s) * s := by
  have u : b ≤ s := by rw [j]; exact Nat.le_mul_of_pos_left _ h
  have t : 0 < s := h.trans_le u
  have v : 1 + cutColsTime n b + 1 + cutTime b s + 1 + 3 ≤ 64 * (n+s) * s := by
    simp only [cutColsTime,cutTime,loopCost]
    nlinarith
  have y := thin_clip g e K n h j f
  unfold clipTime
  nlinarith

theorem slab (g : MM.Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n k : ℕ) (h : 0 < b) (j : s = b*b) (f : s ≤ N) :
    sumTime d K n k b s ≤ (2*TimeSplit.fee C ε N + 128) * (n+s) * (k*b+s) := by
  have t : 0 < s := by rw [j]; positivity
  have v : blocks k b * s ≤ k*b+s := by
    rw [j,← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (blocks_le k b)
  have r := Nat.le_mul_of_pos_right (blocks k b) t
  have a := Nat.mul_le_mul_left (blocks k b) (one_clip g e K n h j f)
  have c := Nat.mul_le_mul_left ((2*TimeSplit.fee C ε N + 64)*(n+s)) v
  have u : 9 + loopCost n (loopCost s (loopCost (blocks k b) 6)) ≤
      64*(n+s)*(k*b+s) := by
    have := Nat.mul_le_mul_left n v
    unfold loopCost; nlinarith [show n*s ≤ n*(k*b+s) from Nat.mul_le_mul_left _ (Nat.le_add_left _ _),Nat.le_mul_of_pos_right n t,Nat.le_mul_of_pos_right s t]
  change 5 + (3 + blocks k b*(clipTime d K n b s + 3)) + 1 +
    loopCost n (loopCost s (loopCost (blocks k b) 6)) ≤ _
  nlinarith

end Batched

end
end FastLDMI.Gliding
