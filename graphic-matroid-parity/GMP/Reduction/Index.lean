import GMP.Reduction.Sort

/-!
# Two-way dense numbering by scalar masks

The IDs present in a list are marked in a Boolean array. The increasing
scan produces an array of original IDs, and one further pass installs
their inverse numbers. Outside this domain the inverse defaults to zero.
-/

namespace GMP.Reduction

open Finset

variable {n : ℕ}

structure Index (n : ℕ) where
  original : Array (Fin n)
  number : Vector ℕ n

namespace Index

def mark : List (Fin n) → Vector Bool n
  | [] => Vector.replicate n false
  | x :: xs => (mark xs).set x.val true

theorem mark_get (xs : List (Fin n)) (i : Fin n) :
    (mark xs)[i.val] = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mark]
  | cons x xs ih =>
    by_cases he : x = i
    · simp [mark,he]
    · have ne : x.val ≠ i.val := fun h => he (Fin.ext h)
      simp [mark,Vector.getElem_set_ne,ne,ih,Ne.symm he]

def scan (xs : List (Fin n)) :=
  let b := mark xs
  (List.finRange n).filter fun i => b[i.val]

theorem scan_sorted (xs : List (Fin n)) : (scan xs).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

theorem scan_eq {S : Finset (Fin n)} {xs : List (Fin n)}
    (h : ∀ i, i ∈ xs ↔ i ∈ S) : scan xs = S.sort (· ≤ ·) := by
  apply (scan_sorted xs).eq_of_mem_iff S.sortedLT_sort.pairwise
  intro i
  simp [scan,mark_get,h]

def write : List (Fin n) → ℕ → Vector ℕ n
  | [], _ => Vector.replicate n 0
  | x :: xs, j => (write xs (j+1)).set x.val j

theorem write_get (xs : List (Fin n)) (j : ℕ) (i : Fin n) (hi : i ∈ xs) :
    (write xs j)[i.val] = j + xs.idxOf i := by
  induction xs generalizing j with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases he : x = i
    · simp [write,he]
    · have ne : x.val ≠ i.val := fun h => he (Fin.ext h)
      have hm := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      rw [write,Vector.getElem_set_ne _ _ ne,ih _ hm,List.idxOf_cons_ne _ he]
      omega

def make (xs : List (Fin n)) : Index n :=
  let ids := scan xs
  ⟨ids.toArray,write ids 0⟩

structure Correct (idx : Index n) (S : Finset (Fin n)) : Prop where
  original : idx.original = (S.sort (· ≤ ·)).toArray
  number : ∀ i ∈ S, idx.number[i.val] = (S.sort (· ≤ ·)).idxOf i

theorem make_correct {S : Finset (Fin n)} {xs : List (Fin n)}
    (h : ∀ i, i ∈ xs ↔ i ∈ S) : Correct (make xs) S := by
  unfold make
  rw [scan_eq h]
  refine ⟨rfl,fun i hi => ?_⟩
  exact (write_get _ 0 _ ((Finset.mem_sort _).mpr hi)).trans (Nat.zero_add _)

variable {idx : Index n} {S : Finset (Fin n)}

theorem Correct.size (h : idx.Correct S) : idx.original.size = S.card := by
  rw [h.original]
  simp

/-- Read a small label's original identifier. -/
def Correct.from (h : idx.Correct S) (i : Fin S.card) :=
  idx.original[i.val]'(h.size.symm ▸ i.isLt)

theorem Correct.from_eq (h : idx.Correct S) (i : Fin S.card) :
    h.from i = S.orderEmbOfFin rfl i := by
  unfold Correct.from
  rw [S.orderEmbOfFin_apply]
  simp only [h.original,List.getElem_toArray]
  rfl

/-- Translate a known active original vertex by a single array lookup. -/
def Correct.to (h : idx.Correct S) (x : ↥S) : Fin S.card :=
  ⟨idx.number[x.val.val],by
    rw [h.number _ x.property,← S.orderIsoOfFin_symm_apply rfl x]
    exact Fin.isLt _⟩

theorem Correct.to_eq (h : idx.Correct S) (x : ↥S) :
    h.to x = (S.orderIsoOfFin rfl).symm x := by
  apply Fin.ext
  exact (h.number _ x.property).trans (S.orderIsoOfFin_symm_apply rfl x).symm

end Index
end GMP.Reduction
