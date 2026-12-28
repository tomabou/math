import GMP.Near.Short.Library

/-!
# Local list numbers, global registration indices and original row names
-/

namespace GMP.Near.Short

open GMP.Near.Bins

def occur (z : Depot) (u j : ℕ) := original z.1.2 0 (first z.1.2 u+j)

variable {z : Depot} {y : Feed} {u i j : ℕ}

theorem in_order {a : Prepared}
    (hj : j < number a u) : first a u+j < past a u := by
  unfold number at hj
  omega

theorem occurrence (h : Stock z) (hu : u < owners (file z))
    (hj : j < number z.1.2 u) :
    occur z u j < Bins.length z ∧ owner (file z) (occur z u j) = u :=
  h.ready.entry (by decide : 0 < 4) hu (Nat.le_add_right _ _) (in_order hj)

theorem position (h : Stock z) (hu : u < owners (file z)) (hj : j < number z.1.2 u) :
    positionOf z.1.2 0 (occur z u j) = first z.1.2 u+j :=
  h.ready.invert (by decide : 0 < 4) ((in_order hj).trans_le (h.ready.bound hu))

theorem total_injection (h : Stock z) (labels : Records y (file z))
    (hu : u < owners (file z)) : number z.1.2 u ≤ Near.length y.1.1 u := by
  rw [← Finset.card_range (number z.1.2 u),Near.length]
  apply Finset.card_le_card_of_injOn (occur z u)
  · intro i hi
    obtain ⟨lt,eq⟩ := occurrence h hu (Finset.mem_range.mp hi)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt.trans_eq labels.length),?_⟩
    rw [labels.registered lt]
    exact eq
  intro i hi j hj eq
  have left := position h hu (Finset.mem_range.mp hi)
  rw [eq,position h hu (Finset.mem_range.mp hj)] at left
  exact Nat.add_left_cancel left.symm

theorem all_occurrences (h : Stock z) (hi : i < Bins.length z)
    (owner_eq : owner (file z) i = u) :
    ∃ j < number z.1.2 u, occur z u j = i := by
  obtain ⟨lo,lt⟩ := h.ready.inside (by decide : 0 < 4) hi
  subst u
  refine ⟨positionOf z.1.2 0 i-first z.1.2 (owner (file z) i),?_,?_⟩
  · unfold number
    exact Nat.sub_lt_sub_right lo lt
  rw [occur,file,Nat.add_sub_of_le lo]
  exact h.ready.read (by decide : 0 < 4) hi

theorem member_iff (h : Stock z) (labels : Records y (file z))
    (hu : u < owners (file z)) :
    member y.1.1 u i ↔ ∃ j < number z.1.2 u, Bins.row (file z) (occur z u j) = i := by
  rw [labels.candidate]
  constructor
  · rintro ⟨t,lt,owner_eq,rfl⟩
    obtain ⟨j,hj,eq⟩ := all_occurrences h lt owner_eq
    exact ⟨j,hj,congrArg (Bins.row (file z)) eq⟩
  rintro ⟨j,hj,eq⟩
  obtain ⟨lt,high⟩ := occurrence h hu hj
  exact ⟨_,lt,high,eq⟩

end GMP.Near.Short
