import GMP.Time.Reserve

/-!
# Existence and uniqueness for sparse backings

Use the dense prefix of length n and give index i the three consecutive
cells i, value i, i. This is an existence witness in the semantics.
Reservation itself still starts with an empty prefix in arbitrary storage.
-/

namespace GMP.Cost.Sparse

open GMP.Structures.Raw

private def dense (s : Sparse) : Array ℕ :=
  Array.ofFn fun k : Fin (3*s.size) =>
    if k.val % 3 = 1 then s.value (k.val / 3) else k.val / 3

private theorem entry (s : Sparse) (i j : ℕ) (hi : i < s.size) (hj : j < 3) :
    cell (dense s) (3*i+j) = if j = 1 then s.value i else i := by
  have bound : 3*i + j < (dense s).size := by
    rw [dense,Array.size_ofFn]
    omega
  have row : (3*i+j)/3 = i := by omega
  have col : (3*i+j)%3 = j := by omega
  rw [cell,Array.getElem?_eq_getElem bound,Option.getD_some]
  simp only [dense,Array.getElem_ofFn,row,col]

/-- Every logical sparse array admits a concrete backing. -/
theorem representable (s : Sparse) : ∃ a : Backing, s.Models a := by
  let a : State := (s.size,dense s)
  have place (i : ℕ) (hi : i < s.size) : pos a i = i := by
    simpa [pos,a] using entry s i 0 hi (by decide)
  have index (i : ℕ) (hi : i < s.size) : key a i = i := by
    simpa [key,a] using entry s i 2 hi (by decide)
  have ok : Valid s.size a := by
    refine ⟨by simp [a,dense],le_rfl,?_,?_⟩
    · intro j hj
      rw [index j hj]
      exact hj
    · intro j hj
      rw [index j hj,place j hj]
  refine ⟨(s.size,a),rfl,ok,?_⟩
  intro i
  change Structures.Raw.value a i = s.value i
  by_cases hi : i < s.size
  · have h : Seen a i := by
      rw [Seen,place i hi,index i hi]
      exact ⟨hi,rfl⟩
    rw [Structures.Raw.value,ite_eq_left h]
    simpa [data,a] using entry s i 1 hi (by decide)
  have h : ¬ Seen a i := by
    intro hit
    apply hi
    rw [← hit.2]
    exact ok.within _ hit.1
  rw [Structures.Raw.value,ite_eq_right h,s.outside i (Nat.le_of_not_gt hi)]

/-- Two logical states represented by the same backing coincide. -/
theorem Models.unique {s t : Sparse} {a : Backing} (h : s.Models a) (g : t.Models a) :
    s = t := by
  have dims : s.size = t.size := h.1.symm.trans g.1
  have values : s.value = t.value := funext fun i => (h.2.2 i).symm.trans (g.2.2 i)
  cases s
  cases t
  cases dims
  cases values
  rfl

end GMP.Cost.Sparse
