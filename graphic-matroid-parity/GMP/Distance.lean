import UMP.Growth
import UMP.AugmentBases

/-!
# Distance, tightness and completion after a batch

The ambient matrix need not have full row rank. The lower bound `ℓ` applies to
single gains only. In particular it is valid at an optimum and need not be
attained at the start of a table. A batch is specified by its *final* real
selection, without requiring a sequence of feasible intermediate selections.

The determinant subdivision and projection in the first lemma are Matoya's
proved results in the pinned UMP dependency.
-/

namespace GMP

open UMP Finset
open scoped symmDiff

variable {F : Type} [Field F] {n m : ℕ} {A : PairMatrix F n m}
variable {s t u : Selection m} {i j ℓ : ℕ}

/-- Feasibility together with the exclusion of all augmentations shorter than `ℓ`. -/
structure Lower (A : PairMatrix F n m) (s : Selection m) (ℓ : ℕ) : Prop where
  feasible : Independent A s
  length : ∀ t, Gain A s t → ℓ ≤ distance s t

/-- A table reporting `i` successes at distance `ℓ` must return this real selection. -/
structure Tight (A : PairMatrix F n m) (s t : Selection m) (i ℓ : ℕ) : Prop where
  feasible : Independent A t
  count : t.card = s.card + i
  dist : distance s t = i * ℓ

/-- Twice the signed slack. This integer convention avoids truncation for smaller targets. -/
def slack₂ (ℓ : ℕ) (s t : Selection m) : ℤ :=
  (distance s t : ℤ) - ((t.card : ℤ) - s.card) * ℓ

/-- Single-gain lower bounds extend to every independent target. -/
theorem Lower.comparison (hs : Lower A s ℓ) (ht : Independent A t) :
    (t.card - s.card) * ℓ ≤ distance s t := by
  by_cases hc : s.card ≤ t.card
  · obtain ⟨B, hbs, hbt, hspan, hlift⟩ := UMP.project_comparison hs.feasible ht hc
    apply UMP.Augment.comparison_bound hbs hbt hc hspan
    intro v hv
    exact hs.length v ⟨hlift v hv.1, hv.2⟩
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc), zero_mul]
    exact Nat.zero_le _

theorem Lower.slack_nonneg (hs : Lower A s ℓ) (ht : Independent A t) :
    0 ≤ slack₂ ℓ s t := by
  apply sub_nonneg.mpr
  by_cases hc : s.card ≤ t.card
  · rw [← Nat.cast_sub hc]
    exact_mod_cast hs.comparison ht
  · have hle : (t.card : ℤ) - s.card ≤ 0 := by omega
    exact (mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg _)).trans
      (Int.natCast_nonneg _)

/-- The sharp bound `2 |t|` survives before replacing it by the row count. -/
theorem Lower.deficit (hs : Lower A s ℓ) (ht : Independent A t) :
    (t.card - s.card) * (ℓ + 1) ≤ 2 * t.card := by
  by_cases hc : s.card ≤ t.card
  · have := hs.comparison ht
    have := UMP.distance_overlap s t
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc), zero_mul]
    exact Nat.zero_le _

theorem Lower.gap (hs : Lower A s ℓ) (ht : Independent A t) :
    (t.card - s.card) * (ℓ + 1) ≤ n :=
  (hs.deficit ht).trans ht.bound

theorem Tight.refl (hs : Independent A s) (ℓ : ℕ) : Tight A s s 0 ℓ :=
  ⟨hs, rfl, by simp [distance]⟩

theorem Tight.of_gain (h : Gain A s t) (hd : distance s t = ℓ) : Tight A s t 1 ℓ :=
  ⟨h.1, h.2, by simpa only [one_mul]⟩

theorem Tight.zero (ht : Tight A s t 0 ℓ) : s = t := by
  have hd := ht.dist
  rw [zero_mul, distance, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero] at hd
  exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp hd.1) (sdiff_eq_empty_iff_subset.mp hd.2)

theorem Tight.slack_zero (ht : Tight A s t i ℓ) : slack₂ ℓ s t = 0 := by
  simp only [slack₂, ht.dist, ht.count, Nat.cast_mul, Nat.cast_add, add_sub_cancel_left,
    sub_self]

/-- Exact correction for undoing previous changes. -/
theorem Tight.slack_identity (ht : Tight A s t i ℓ) (u : Selection m) :
    slack₂ ℓ t u = slack₂ ℓ s u + 2 * (((s ∆ t) ∩ (t ∆ u)).card : ℤ) := by
  have htri : (distance s u : ℤ) + 2 * (((s ∆ t) ∩ (t ∆ u)).card : ℤ) =
      (distance s t : ℤ) + distance t u := by
    exact_mod_cast UMP.distance_triangle_exact s t u
  have hs := ht.slack_zero
  unfold slack₂ at *
  rw [sub_mul] at hs
  rw [sub_mul, sub_mul]
  omega

/-- Tight updates preserve the lower bound, even if the table changes several pairs at once. -/
theorem Tight.lower (ht : Tight A s t i ℓ) (hs : Lower A s ℓ) : Lower A t ℓ := by
  refine ⟨ht.feasible, ?_⟩
  intro v hv
  have h := hs.comparison hv.1
  rw [hv.2, ht.count, show s.card + i + 1 - s.card = i+1 by omega, Nat.succ_mul] at h
  have htri := UMP.distance_triangle_exact s t v
  rw [ht.dist] at htri
  omega

/-- Consecutive tables of the same length cannot undo any real pair change. -/
theorem Tight.append (ht : Tight A s t i ℓ) (hu : Tight A t u j ℓ) (hs : Lower A s ℓ) :
    Disjoint (s ∆ t) (t ∆ u) ∧ Tight A s u (i+j) ℓ := by
  have hc : u.card = s.card + (i+j) := by rw [hu.count, ht.count, Nat.add_assoc]
  have hb := hs.comparison hu.feasible
  rw [hc, Nat.add_sub_cancel_left, Nat.add_mul] at hb
  have htri := UMP.distance_triangle_exact s t u
  rw [ht.dist, hu.dist] at htri
  have hz : ((s ∆ t) ∩ (t ∆ u)).card = 0 := by omega
  refine ⟨disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz), hu.feasible, hc, ?_⟩
  rw [Nat.add_mul]
  omega

theorem Tight.support_subset (ht : Tight A s t i ℓ) (hu : Tight A t u j ℓ)
    (hs : Lower A s ℓ) : s ∆ t ⊆ s ∆ u := by
  intro p hp
  have hn : p ∉ t ∆ u := fun h => disjoint_left.mp (ht.append hu hs).1 hp h
  simp only [Finset.symmDiff_def, mem_union, mem_sdiff] at hp hn ⊢
  tauto

/-- Old columns remain in the span of the new selection. -/
theorem Tight.span (ht : Tight A s t i ℓ) (hs : Lower A s ℓ) :
    Submodule.span F (Set.range (columns A s)) ≤ Submodule.span F (Set.range (columns A t)) := by
  by_cases hz : i = 0
  · subst i
    rw [ht.zero]
  apply UMP.Augment.nearest_span hs.feasible ht.feasible (by rw [ht.count]; omega)
  intro v hv hc
  have hb := hs.comparison hv
  rw [hc, ht.count, Nat.add_sub_cancel_left] at hb
  rw [ht.dist]
  exact hb

/-- Starting with any stock of unit columns completing the initial basis, exactly
two of those columns per successful augmentation can be removed. -/
theorem Tight.retain (ht : Tight A s t i ℓ) (hs : Lower A s ℓ)
    {Z : Finset (Fin n)} (hZ : UMP.Augment.Completed A s Z) :
    ∃ W ⊆ Z, UMP.Augment.Completed A t W ∧ (Z \ W).card = 2 * i := by
  obtain ⟨W, hw, hc⟩ := UMP.Augment.retain_singletons hZ ht.feasible (ht.span hs)
  refine ⟨W, hw, hc, ?_⟩
  rw [card_sdiff_of_subset hw]
  have := hZ.2
  have := hc.2
  have := ht.count
  omega

/-- Failing a fresh length check advances by two, by parity of a gain. -/
theorem Lower.advance (hs : Lower A s (2 * i + 1))
    (h : ¬ ∃ t, Gain A s t ∧ distance s t = 2 * i + 1) :
    Lower A s (2 * (i+1) + 1) := by
  refine ⟨hs.feasible, ?_⟩
  intro v hv
  have := hs.length _ hv
  have hne : distance s v ≠ 2 * i + 1 := fun he => h ⟨v, hv, he⟩
  have := hv.length
  omega

end GMP
