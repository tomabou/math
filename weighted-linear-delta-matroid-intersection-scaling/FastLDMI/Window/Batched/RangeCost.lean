import FastLDMI.Window.Batched.SliceCost

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}

theorem patch_bound (g : MM.Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (Z : Zones k p) (n a : ℕ) (h : 0 < b) (j : s = b*b) (f : s ≤ N) :
    patchCost d K b s n Z a + 3 ≤
      ((2*TimeSplit.fee C ε N + 200)*(n+s+k+1))*((touched Z s a).card*b+s) := by
  let r := (touched Z s a).card
  have t : 0 < s := by rw [j]; positivity
  have x := slab g e K n r h j f
  have i : r+s ≤ r*b+s := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h) _
  have w : 1 + loopCost n (loopCost r 6) + 1 + loopCost r (loopCost s 12) + 1 ≤ 72*(n+s)*(r+s) := by
    unfold loopCost; nlinarith
  have u := w.trans (Nat.mul_le_mul_left _ i)
  have y := support_cost (touch Z s a) t
  change _ ≤ 100*(k+1)*(r+s) at y
  have v := y.trans (Nat.mul_le_mul_left _ i)
  unfold patchCost sparseCost
  change _ + (_ + sumTime d K n r b s) + 3 ≤ _ * (r*b+s)
  generalize r*b+s = z at x u v ⊢
  linarith only [u,x,v,show 0 ≤ 2*TimeSplit.fee C ε N*(k+1)*z from Nat.zero_le _,
    show 0 ≤ 100*(k+1)*z from Nat.zero_le _]

theorem touches (c : Zones.Convex Z) (a : Zones.Bounded Z H) (h : H ≤ 2*b)
    (j : s = b*b) : (∑ i : Fin (blocks p s), ((touched Z s i.val).card*b+s)) ≤
      k*b+3*(p+s) := by
  have g (i : Fin (blocks p s)) :
      (touched Z s i.val).card ≤ (arrivals Z s i.val).card+H := by
    by_cases v : s*i.val < p
    · let y : Fin p := ⟨s*i.val,v⟩
      have u : touched Z s i.val ⊆ arrivals Z s i.val ∪ mask (fun i => Z i y) := by
        intro q t
        by_cases r : q ∈ arrivals Z s i.val
        · exact mem_union_left _ r
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,at_boundary c v t r⟩)
      exact (card_le_card u).trans ((card_union_le _ _).trans (Nat.add_le_add_left (a y) _))
    have z : touched Z s i.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j t
      obtain ⟨j,r,_⟩ := hit_iff.mp t
      omega
    rw [z,card_empty]; exact Nat.zero_le _
  have l (i : Fin (blocks p s)) :
      (touched Z s i.val).card*b+s ≤ (arrivals Z s i.val).card*b+3*s := by
    have u := Nat.mul_le_mul_right b ((g i).trans (Nat.add_le_add_left h _))
    rw [add_mul,mul_assoc,← j] at u
    omega
  refine (sum_le_sum (fun i _ => l i)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (arrivals_total Z s))
    (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (blocks_le p s))

end Batched

end
end FastLDMI.Gliding
