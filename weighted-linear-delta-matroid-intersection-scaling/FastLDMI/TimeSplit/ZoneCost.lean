import FastLDMI.TimeSplit.Restricted

/-!
# Total cost of one product with interval-supported updates
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset
variable {s k r H : ℕ} {Z : Zones k p}
variable {ε C : ℝ} {N u : ℕ}

theorem touched_le (Z : Zones k p) (s g : ℕ) : (touched Z s g).card ≤ k :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem packed_cost (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n r : ℕ) (h : 0 < s) (f : s ≤ N) (cover : s ≤ u^4) :
    packedCost d K n r s ≤ (fee C ε N + 200) * (n+s) * (r+s) * u := by
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cover; omega
  have a : 1 + loopCost n (loopCost r 6) + 1 + loopCost r (loopCost s 12) + 1 ≤
      72*(n+s)*(r+s) := by
    unfold loopCost
    nlinarith
  have b := panel_cost g e K n r h f cover
  have t := Nat.le_mul_of_pos_right (72*(n+s)*(r+s)) pu
  unfold packedCost
  nlinarith

theorem support_cost (b : Flags k) (h : 0 < s) :
    3 + scanCost k s + 1 + (compact b).cost + 1 + 1 + 3 ≤
      100*(k+1)*((mask b).card+s) := by
  have r : (mask b).card ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have a := compact_bound b
  simp only [scanCost,loopCost]
  nlinarith

theorem process_bound (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (Z : Zones k p) (n a : ℕ) (h : 0 < s) (f : s ≤ N) (cover : s ≤ u^4) :
    processCost d K s n Z a + 3 ≤
      ((fee C ε N + 200) * (n+s+k+1) * u) * ((touched Z s a).card+s) := by
  let r := (touched Z s a).card
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cover; omega
  have x := packed_cost g e K n r h f cover
  have y := support_cost (touch Z s a) h
  change _ ≤ 100*(k+1)*(r+s) at y
  have z : 100*(k+1)*(r+s) ≤ (fee C ε N + 200)*(k+1)*(r+s)*u := by
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 100 ≤ fee C ε N + 200 by omega))) (Nat.le_mul_of_pos_right _ pu)
  unfold processCost
  change _ + packedCost d K n r s + 3 ≤ _ * (r+s)
  nlinarith

theorem restricted_bound (g : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (n : ℕ) (c : Zones.Convex Z) (b : Zones.Bounded Z s)
    (h : 0 < s) (f : s ≤ N) (cover : s ≤ u^4) :
    restrictedCost d K s n Z ≤
      (fee C ε N + 300) * (n+s+k+1) * (k+2*p+2*s) * u := by
  let a := (fee C ε N + 200) * (n+s+k+1) * u
  have cost : ∑ j : Fin (blocks p s), (processCost d K s n Z j.val + 3) ≤
      a * (k+2*p+2*s) := by
    refine le_trans (sum_le_sum (fun j _ => process_bound g e K Z n j.val h f cover)) ?_
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_left _ (by have := touched_total c b; have := blocks_le p s; omega)
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cover; omega
  have base : 8 + loopCost n (loopCost p 8) ≤ 100*(n+s+k+1)*(k+2*p+2*s) := by
    unfold loopCost; nlinarith
  have t := Nat.le_mul_of_pos_right (100*(n+s+k+1)*(k+2*p+2*s)) pu
  unfold restrictedCost totalCost
  unfold a at cost
  nlinarith

end
end FastLDMI.TimeSplit
