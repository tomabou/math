import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.TakeDrop

/-!
Extraction of the small common support from a list satisfying O2.
Add *all* fresh labels of a support if it contains two or more. In that
case at least half are in the unknown cover, also for odd counts.
This avoids a choice of pairs, and the scan needs no access to the cover.
-/
set_option autoImplicit false
namespace NR15.Tier
open Finset
variable {I : Type} [DecidableEq I]

def enlarge (J S : Finset I) : Finset I :=
  if (S \ J).card ≤ 1 then J else J ∪ (S \ J)

theorem enlarge_mono (J S : Finset I) : J ⊆ enlarge J S := by
  unfold enlarge
  split
  · exact Subset.rfl
  · exact subset_union_left

theorem enlarge_covers (J S : Finset I) : (S \ enlarge J S).card ≤ 1 := by
  unfold enlarge
  split
  · assumption
  · have h : S ⊆ J ∪ (S \ J) := by
      intro i hi
      by_cases e : i ∈ J
      · exact mem_union_left _ e
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi, e⟩)
    rw [sdiff_eq_empty_iff_subset.mpr h]; simp

theorem enlarge_charge {J S C : Finset I} (old : J.card ≤ 2 * (J ∩ C).card)
    (hit : (S \ C).card ≤ 1) :
    (enlarge J S).card ≤ 2 * (enlarge J S ∩ C).card := by
  unfold enlarge
  split
  · exact old
  next n =>
    have small : ((S \ J) \ C).card ≤ 1 := by
      apply le_trans _ hit
      apply card_le_card
      intro i hi
      obtain ⟨e, ne⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1, ne⟩
    have part := card_sdiff_add_card_inter (S \ J) C
    have dis : Disjoint J (S \ J) := disjoint_sdiff
    have dis' : Disjoint (J ∩ C) ((S \ J) ∩ C) :=
      dis.mono inter_subset_left inter_subset_left
    rw [card_union_of_disjoint dis, union_inter_distrib_right, card_union_of_disjoint dis']
    omega

def scan (J : Finset I) (L : List (Finset I)) := L.foldl enlarge J

def common (L : List (Finset I)) := scan ∅ L

theorem scan_mono (J : Finset I) (L : List (Finset I)) :
    J ⊆ scan J L := by
  induction L generalizing J with
  | nil => exact Subset.rfl
  | cons S L ih => exact (enlarge_mono J S).trans (ih _)

theorem scan_covers {S : Finset I} {L : List (Finset I)} (J : Finset I) (h : S ∈ L) :
    (S \ scan J L).card ≤ 1 := by
  induction L generalizing J with
  | nil => simp at h
  | cons T L ih =>
    rcases List.mem_cons.mp h with eq | ht
    · subst T
      apply le_trans _ (enlarge_covers J S)
      apply card_le_card
      intro i hi
      obtain ⟨e, ne⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨e, fun a => ne (scan_mono (enlarge J S) L a)⟩
    · exact ih _ ht

theorem scan_charge {J C : Finset I} {L : List (Finset I)}
    (old : J.card ≤ 2 * (J ∩ C).card)
    (hit : ∀ S ∈ L, (S \ C).card ≤ 1) :
    (scan J L).card ≤ 2 * (scan J L ∩ C).card := by
  induction L generalizing J with
  | nil => exact old
  | cons S L ih =>
    exact ih (enlarge_charge old (hit S (by simp)))
      (fun T h => hit T (List.mem_cons_of_mem _ h))

theorem common_card {C : Finset I} {L : List (Finset I)}
    (hit : ∀ S ∈ L, (S \ C).card ≤ 1) :
    (common L).card ≤ 2 * C.card :=
  (scan_charge (J := ∅) (by simp) hit).trans
    (Nat.mul_le_mul_left 2 (card_le_card inter_subset_right))

def batch (J : Finset I) : List (Finset I) → Finset I
  | [] => J
  | S :: L => batch J L ∪ S

theorem batch_contains (J : Finset I) (L : List (Finset I)) :
    J ⊆ batch J L ∧ ∀ S ∈ L, S ⊆ batch J L := by
  induction L with
  | nil => simp [batch]
  | cons T L ih =>
    rw [batch]
    refine ⟨ih.1.trans subset_union_left, ?_⟩
    intro S h
    rcases List.mem_cons.mp h with eq | ht
    · subst S; exact subset_union_right
    · exact (ih.2 S ht).trans subset_union_left

theorem batch_card {J : Finset I} {L : List (Finset I)}
    (hit : ∀ S ∈ L, (S \ J).card ≤ 1) :
    (batch J L).card ≤ J.card + L.length := by
  induction L with
  | nil => simp [batch]
  | cons T L ih =>
    have b := ih (fun S h => hit S (List.mem_cons_of_mem _ h))
    have small : (T \ batch J L).card ≤ 1 := by
      apply le_trans _ (hit T (by simp))
      apply card_le_card
      intro i hi
      obtain ⟨e, ne⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨e, fun a => ne ((batch_contains J L).1 a)⟩
    have dis : Disjoint (batch J L) (T \ batch J L) := disjoint_sdiff
    have eq : batch J L ∪ T = batch J L ∪ (T \ batch J L) := by
      ext i
      simp only [mem_union, mem_sdiff]
      tauto
    rw [batch, eq, card_union_of_disjoint dis, List.length_cons]
    omega

theorem common_batch_bound {C : Finset I} {L Q : List (Finset I)} {m : ℕ}
    (hit : ∀ S ∈ L, (S \ C).card ≤ 1)
    (size : 2 * C.card ≤ 3 * (m - 1))
    (sub : ∀ S ∈ Q, S ∈ L) (len : Q.length ≤ m) :
    (batch (common L) Q).card ≤ 4 * m := by
  have c := common_card hit
  have h : ∀ S ∈ Q, (S \ common L).card ≤ 1 :=
    fun S h => scan_covers _ (sub S h)
  have b := batch_card h
  omega

end NR15.Tier
