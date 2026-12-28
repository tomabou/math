import GMP.Locality.Certify

/-! Counting the scalar positions in a parity certificate. -/

namespace GMP.Execution.Locality.Joining

open Finset

variable {L V : Type} [DecidableEq L] [DecidableEq V]
  {I : Finset ((L × Bool) × Bool)} {e : L × Bool → V × V} {J : Finset L}

theorem paired_fixed_subset (I : Finset ((L × Bool) × Bool))
    (S : Finset (L × Bool)) : paired (fixed I S) ⊆ I := by
  rintro ⟨i, b⟩ h
  have ends := (mem_fixed.mp (mem_paired.mp h)).2
  cases b
  · exact ends.1
  · exact ends.2

theorem Certifies.four (h : Certifies I e J) : 4 * J.card ≤ I.card := by
  have left := card_le_card h.selected
  have right := card_le_card (paired_fixed_subset I (paired J))
  rw [count_paired] at left right
  omega

variable [Fintype V]

theorem Certifies.other (h : Certifies I e J) (room : 2 * J.card + 3 ≤ Fintype.card V)
    {b : L} (hb : b ∉ J) :
    ∃ c : Bool, ((b, c), false) ∈ I ∧ ((b, c), true) ∈ I := by
  by_contra none
  have sub : fixed I (paired (insert b J)) ⊆ paired J := by
    rintro ⟨j, c⟩ hi
    obtain ⟨p, both⟩ := mem_fixed.mp hi
    rcases mem_insert.mp (mem_paired.mp p) with eq | mem
    · change j = b at eq
      subst j
      exact False.elim (none ⟨c, both⟩)
    · exact mem_paired.mpr mem
  apply h.blocks room (insert b J) (card_insert_of_notMem hb)
  exact fun T hT hn => h.original.1 T (fun _ t => sub (hT t)) hn

variable [Fintype L]

theorem Certifies.lower (h : Certifies I e J) (room : 2 * J.card + 3 ≤ Fintype.card V) :
    2 * Fintype.card L + 2 * J.card ≤ I.card := by
  let K : Finset L := univ \ J
  let D := fixed I (paired K)
  have cov : K ⊆ D.image Prod.fst := by
    intro b hb
    obtain ⟨c, ends⟩ := h.other room (mem_sdiff.mp hb).2
    exact mem_image.mpr ⟨(b, c), mem_fixed.mpr ⟨mem_paired.mpr hb, ends⟩, rfl⟩
  have ksize : K.card ≤ D.card := le_trans (card_le_card cov) card_image_le
  have dis : Disjoint (paired J) D := by
    refine disjoint_left.mpr fun i ji di => ?_
    exact (mem_sdiff.mp (mem_paired.mp (mem_fixed.mp di).1)).2 (mem_paired.mp ji)
  have all : paired J ∪ D ⊆ fixed I univ := by
    intro i hi
    rcases mem_union.mp hi with a | b
    · exact mem_fixed.mpr ⟨mem_univ _, (mem_fixed.mp (h.selected a)).2⟩
    · exact mem_fixed.mpr ⟨mem_univ _, (mem_fixed.mp b).2⟩
  have left := card_le_card all
  rw [card_union_of_disjoint dis, count_paired] at left
  have right := card_le_card (paired_fixed_subset I univ)
  rw [count_paired] at right
  have split : K.card = Fintype.card L - J.card := by
    rw [show K = univ \ J from rfl, card_sdiff_of_subset (subset_univ J), card_univ]
  omega

/-- Delete every singleton observation. -/
theorem Certifies.prune (h : Certifies I e J) :
    Certifies (paired (fixed I univ)) e J := by
  have eq (S : Finset (L × Bool)) : fixed (paired (fixed I univ)) S = fixed I S := by
    ext i
    simp
  refine characterize.mpr ⟨h.original.1, ?_, ?_⟩
  · rw [eq]
    exact h.selected
  · intro room B count
    rw [eq]
    exact h.blocks room B count

theorem Certifies.even_card (h : Certifies I e J)
    (least : ∀ I', Certifies I' e J → I.card ≤ I'.card) : Even I.card := by
  have left := least _ h.prune
  have right := card_le_card (paired_fixed_subset I univ)
  rw [count_paired] at left right
  exact ⟨(fixed I univ).card, by omega⟩

omit [Fintype L] in
theorem saturated (good : Forest e (paired J)) (n : Fintype.card V ≤ 2 * J.card + 2) :
    Certifies (paired (paired J)) e J ∧ (paired (paired J)).card = 4 * J.card := by
  constructor
  · refine characterize.mpr ⟨good, ?_, fun room => False.elim (by omega)⟩
    exact fun _ a => mem_fixed.mpr ⟨a, mem_paired.mpr a, mem_paired.mpr a⟩
  · rw [count_paired, count_paired]
    omega

end GMP.Execution.Locality.Joining
