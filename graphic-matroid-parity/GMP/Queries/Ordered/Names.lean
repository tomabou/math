import GMP.Queries.Ordered.Rank
import Mathlib.Data.Finset.Card

/-!
# Consecutive names for the distinct keys

Only keys which really occur will be looked up. At a prefix
boundary we increment the rank precisely at the first record
of a group. The last rank bounds the number of vertex names
even when the records have many duplicate keys.
-/

namespace GMP.Queries.Ordered

open Finset

def distinct (t : Table) (i : ℕ) : Finset ℕ := (range i).image (value t)
def alphabet (t : Table) := distinct t (count t)
def number (t : Table) (x : ℕ) := (distinct t (rank t x)).card

variable {t : Table} {i j x y : ℕ}

theorem mem_distinct : x ∈ distinct t i ↔ ∃ j < i, value t j = x := by
  simp [distinct]

theorem mem_alphabet : x ∈ alphabet t ↔ ∃ i < count t, value t i = x := mem_distinct

theorem distinct_mono (t : Table) (le : i ≤ j) :
    distinct t i ⊆ distinct t j := image_mono _ (range_mono le)

theorem distinct_next (t : Table) (i : ℕ) :
    distinct t (i+1) = insert (value t i) (distinct t i) := by rw [distinct,range_add_one,image_insert]; rfl

theorem Valid.seen (h : Valid t) (hi : i < count t) :
    value t i ∈ distinct t i ↔ 0 < i ∧ value t (i-1) = value t i := by
  rw [mem_distinct]
  constructor
  · rintro ⟨j,hj,eq⟩
    have a := h.ordered (show j ≤ i-1 by omega) (show i-1 < count t by omega)
    have b := h.ordered (Nat.sub_le i 1) hi
    exact ⟨by omega,by omega⟩
  · rintro ⟨pos,eq⟩
    exact ⟨_,by omega,eq⟩

theorem Valid.count_step (h : Valid t) (hi : i < count t) :
    (distinct t (i+1)).card = (distinct t i).card +
      (if 0 < i ∧ value t (i-1) = value t i then 0 else 1) := by
  rw [distinct_next]
  split
  · next e => rw [insert_eq_of_mem ((h.seen hi).mpr e),Nat.add_zero]
  · next e => exact card_insert_of_notMem ((h.seen hi).not.mpr e)

theorem Valid.below (h : Valid t) (hx : x ∈ alphabet t) :
    number t x < (alphabet t).card := by
  apply card_lt_card
  refine ⟨distinct_mono t (h.bound _),fun sub => ?_⟩
  obtain ⟨i,hi,e⟩ := mem_distinct.mp (sub hx)
  have l := (h.lt (q := x) (hi.trans_le (h.bound x))).mp hi
  omega

theorem Valid.strict (h : Valid t) (hx : x ∈ alphabet t) (lt : x < y) :
    number t x < number t y := by
  apply card_lt_card
  refine ⟨distinct_mono t (h.mono lt.le),fun sub => ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_alphabet.mp hx
  have r := (h.lt hi).mpr lt
  obtain ⟨j,hj,e⟩ := mem_distinct.mp (sub (mem_distinct.mpr ⟨_,r,rfl⟩))
  have sm := (h.lt (hj.trans_le (h.bound _))).mp hj
  omega

theorem Valid.injective (h : Valid t) (hx : x ∈ alphabet t) (hy : y ∈ alphabet t)
    (e : number t x = number t y) : x = y := by
  rcases lt_trichotomy x y with lt|eq|lt
  · exact ((h.strict hx lt).ne e).elim
  · exact eq
  · exact ((h.strict hy lt).ne e.symm).elim

end GMP.Queries.Ordered
