import NR15.Flag.Lifetime

/-!
LF5. For one inherited copy, a traversal using too few side branches
moves its nonzero true input strictly earlier than the copy. Since this
property is preserved until the next retirement, it happens at most once
per cell. Arbitrary subsets of the traversed stages can be counted.
-/
set_option autoImplicit false

namespace NR15.Flag
open Finset

/-- Stages are numbered from bottom to top, `earlier i` refers to the
true input just before stage `i`. -/
structure Passage (steps : Finset ℕ) (used : ℕ → ℕ) (hit earlier : ℕ → Prop)
    (L : ℕ) : Prop where
  keep : ∀ i ∈ steps, ∀ j ∈ steps, i < j → earlier (i+1) → earlier j
  cheap : ∀ i ∈ steps, hit i → used i < L → earlier (i+1)
  nonzero : ∀ i ∈ steps, hit i → used i < L → ¬ earlier i

theorem Passage.count {steps : Finset ℕ} {used : ℕ → ℕ} {hit earlier : ℕ → Prop}
    {L : ℕ} (h : Passage steps used hit earlier L) [DecidablePred hit] :
    L * #(steps.filter hit) ≤ L + ∑ i ∈ steps, used i := by
  let t := steps.filter hit
  have rare : #(t.filter (fun i => used i < L)) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi,ui⟩ := mem_filter.mp hi
    obtain ⟨hj,uj⟩ := mem_filter.mp hj
    obtain ⟨si,ei⟩ := mem_filter.mp hi
    obtain ⟨sj,ej⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with a|a|a
    · exact (h.nonzero _ sj ej uj (h.keep _ si _ sj a (h.cheap _ si ei ui))).elim
    · exact a
    · exact (h.nonzero _ si ei ui (h.keep _ sj _ si a (h.cheap _ sj ej uj))).elim
  change L * t.card ≤ _
  rw [← card_filter_add_card_filter_not (s := t) (fun i => used i < L), mul_add]
  refine Nat.add_le_add ((Nat.mul_le_mul_left L rare).trans (by simp)) ?_
  let large := t.filter (fun i => ¬ used i < L)
  calc
    _ = ∑ _ ∈ large, L := by simp [large,mul_comm]
    _ ≤ ∑ i ∈ large, used i := sum_le_sum fun _ hi => le_of_not_gt (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset (Subset.trans (filter_subset _ _) (filter_subset _ _))

/-- Stages outside the scale or outside the current time interval can
be omitted from `steps`. The right side counts only branches in it. -/
theorem cover {α : Type*} (S : Finset α) (steps : α → Finset ℕ)
    (used : α → ℕ → ℕ) (hit earlier : α → ℕ → Prop) [∀ d, DecidablePred (hit d)]
    (L : ℕ) (h : ∀ d ∈ S, Passage (steps d) (used d) (hit d) (earlier d) L) :
    L * (∑ d ∈ S, #((steps d).filter (hit d))) ≤
      L * S.card + ∑ d ∈ S, ∑ i ∈ steps d, used d i := by
  rw [mul_sum]
  have b := sum_le_sum fun d hd => (h d hd).count
  rw [sum_add_distrib] at b
  simpa [mul_comm S.card] using b

/-- Two exceptional stages, e.g. the bottom and top of a cell, can be
handled separately without a monotonicity condition on the exceptions. -/
theorem padded_cover {α : Type*} (S : Finset α) (steps : α → Finset ℕ)
    (used : α → ℕ → ℕ) (hit earlier : α → ℕ → Prop) [∀ d, DecidablePred (hit d)]
    (L : ℕ) (h : ∀ d ∈ S, Passage (steps d) (used d) (hit d) (earlier d) L)
    (overlap : ℕ)
    (bound : overlap ≤ 2*S.card + ∑ d ∈ S, #((steps d).filter (hit d))) :
    L * overlap ≤ L * (3*S.card) + ∑ d ∈ S, ∑ i ∈ steps d, used d i := by
  apply le_trans (Nat.mul_le_mul_left L bound)
  rw [mul_add,show 3*S.card = 2*S.card + S.card by omega,mul_add L (2*S.card) S.card, add_assoc]
  exact Nat.add_le_add_left (cover S steps used hit earlier L h) _

def margin (a b : ℕ) := min (a-2) (b-1)

/-- The interval numbers in each direction are one-based. This includes
the first and last few intervals of zero margin when `L=1`. -/
theorem scale_slots {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (ia : Set.InjOn a (s : Set ι)) (ib : Set.InjOn b (s : Set ι))
    (L : ℕ) (hp : 0 < L) (g : ∀ i ∈ s, margin (a i) (b i) < 2*L) :
    s.card ≤ 7*L := by
  let t := s.filter (fun i => a i < 2*L+2)
  let u := s.filter (fun i => ¬ a i < 2*L+2)
  have sa : t ⊆ s := filter_subset _ _
  have sb : u ⊆ s := filter_subset _ _
  have ta : t.card ≤ 2*L+2 := by
    rw [← card_range (2*L+2)]
    exact card_le_card_of_injOn a (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
      (ia.mono sa)
  have ub : u.card ≤ 2*L+1 := by
    rw [← card_range (2*L+1)]
    refine card_le_card_of_injOn b ?_ (ib.mono sb)
    intro i hi
    have m := g _ (sb hi)
    have n := (mem_filter.mp hi).2
    unfold margin at m
    exact mem_range.mpr (by omega)
  have eq : t.card + u.card = s.card := card_filter_add_card_filter_not _
  omega

end NR15.Flag
