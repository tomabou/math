import GMP.Near.Radix.Sort

/-!
# Proof positions of sorted events

These positions are only used to reason about scan prefixes. Algorithms
that need a position at runtime build a separate inverse table.
-/

namespace GMP.Near.Radix

open GMP.Reduction.ArrayCode

def position (a : Array ℕ) (i : ℕ) := a.toList.idxOf i

variable {n i j : ℕ} {a : Array ℕ} {key : ℕ → Key}

theorem Permutation.read (h : Permutation n a) (hi : i < n) :
    a.toList[i]? = some (load a i) := by
  have lt := hi.trans_eq h.size.symm
  simp [load,lt]

theorem Permutation.member (h : Permutation n a) (hi : i < n) : i ∈ a.toList := by
  obtain ⟨j,hj,eq⟩ := h.onto i hi
  exact List.mem_of_getElem? (by rw [h.read hj,eq])

theorem Permutation.pos_lt (h : Permutation n a) (hi : i < n) : position a i < n := by
  have := List.idxOf_lt_length_of_mem (h.member hi)
  rwa [Array.length_toList,h.size] at this

theorem Permutation.get_pos (h : Permutation n a) (hi : i < n) :
    load a (position a i) = i := by
  have hit := h.read (h.pos_lt hi)
  unfold position at hit ⊢
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (h.member hi)),
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (h.member hi))] at hit
  exact (Option.some.inj hit).symm

theorem Permutation.pos_get (h : Permutation n a) (hi : i < n) :
    position a (load a i) = i :=
  h.injective _ (h.pos_lt (h.valid _ hi)) _ hi (h.get_pos (h.valid _ hi))

theorem Sorted.before (h : Sorted n key a) (hi : i < n) (hj : j < n)
    (le : position a i ≤ position a j) : Before (key i) (key j) := by
  have cmp := h.order _ _ le (h.pos_lt hj)
  rwa [h.get_pos hi,h.get_pos hj] at cmp

theorem Sorted.earlier (h : Sorted n key a) (hi : i < n) (hj : j < n)
    (lt : ¬ Before (key j) (key i)) : position a i < position a j :=
  lt_of_not_ge (fun le => lt (h.before hj hi le))

end GMP.Near.Radix
