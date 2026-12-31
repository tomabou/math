import Rank2.Forest.Certificate

/-!
# Counting checks in a pass

The cutoff is any positive k with 8m ≤ kd. This statement also covers
small m and targets d larger than m. No test of the unknown rank is used.
-/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest
open Matrix Transfer Pencil Internal

variable {m d k n p r : ℕ} {H K : Type} [Fintype H] [Field K]

theorem total_count_le (S : H → Support m)
    (ha : ∀ i j, i ≠ j → Apart (S i) (S j)) : (∑ i, count (S i)) ≤ m := by
  classical
  simp only [count,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin m, 1 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : ∃ i, S i j = true
      · obtain ⟨i,hi⟩ := h
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro k _ hk
          simp [ha _ _ hk.symm j hi]
        · simp
      · simp only [not_exists] at h
        simp [h]
    _ = m := by simp

/-- Components not checked because of their size. -/
theorem large_le (S : H → Support m)
    (ha : ∀ i j, i ≠ j → Apart (S i) (S j))
    (hk : 0 < k) (hd : 8*m ≤ k*d) :
    8 * (Finset.univ.filter fun i => ¬ count (S i) ≤ k).card ≤ d := by
  let u := Finset.univ.filter fun i => ¬ count (S i) ≤ k
  have h : u.card * k ≤ m := by
    calc
      _ = ∑ _i ∈ u, k := by simp
      _ ≤ ∑ i ∈ u, count (S i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact (not_le.mp (Finset.mem_filter.mp hi).2).le
      _ ≤ ∑ i, count (S i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
      _ ≤ _ := total_count_le S ha
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [Nat.mul_assoc,Nat.mul_comm d]
  exact (Nat.mul_le_mul_left 8 h).trans hd

/-- An internal scan up to the first positive tree reads at most mq
entries, where q is the size of that tree. This also bounds a full scan
of trees of size at most k. -/
theorem read_le (S : H → Support m)
    (ha : ∀ i j, i ≠ j → Apart (S i) (S j))
    (u : Finset H) (hu : ∀ i ∈ u, count (S i) ≤ k) :
    (∑ i ∈ u, count (S i)^2) ≤ m*k := by
  calc
    _ ≤ ∑ i ∈ u, count (S i) * k := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (hu i hi)
    _ = (∑ i ∈ u, count (S i)) * k := (Finset.sum_mul ..).symm
    _ ≤ m*k := Nat.mul_le_mul_right _
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (by intros; exact Nat.zero_le _)).trans (total_count_le S ha))

variable {s passive blocked : Support m} {t : Fin m → K}
    {c : H → Candidate m K} {good : H → Prop} [DecidablePred good]
    {a : Data n p m K} {P : Matrix (Fin p) (Fin n) K}

def requests (c : H → Candidate m K) (good : H → Prop) [DecidablePred good]
    (blocked : Support m) (k : ℕ) :=
  count blocked + (Finset.univ.filter fun i => ¬good i ∧ count (c i).supp ≤ k).card

/-- If there were fewer than ⌈d/8⌉ new requests, this pass completes the phase. -/
theorem Certificate.shortfall (hp : Elim.Pivot (atPoint a s t) r P)
    (h : Certificate (feedback P (u a) (v a))
      (Compress.left (atPoint a s t) P (u a))
      (Compress.right (atPoint a s t) P (v a)) s t c good passive blocked)
    (hk : 0 < k) (hd : 8*m ≤ k*d) (hs : 8 * requests c good blocked k < d) :
    Pencil.rank a s < r + d := by
  have hbig := large_le (fun i => (c i).supp) h.apart hk hd
  have hgap := h.gap hp
  rw [Fintype.card_subtype] at hgap
  let bad := Finset.univ.filter fun i => ¬good i
  have hcard := Finset.card_filter_add_card_filter_not (s := bad)
    (fun i => count (c i).supp ≤ k)
  have hle : (bad.filter fun i => ¬count (c i).supp ≤ k).card ≤
      (Finset.univ.filter fun i => ¬count (c i).supp ≤ k).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  unfold bad at hcard hle
  rw [Finset.filter_filter] at hcard
  unfold requests at hs
  omega

end Rank2.Forest
