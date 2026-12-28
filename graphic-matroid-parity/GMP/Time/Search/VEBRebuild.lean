import GMP.Time.Search.VEBFamily

/-!
# A missing cluster starts as a singleton, so only its summary recurses
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

variable {a b c d : ℕ → ℕ} {p h x z i : ℕ} {S T : Set ℕ}

theorem Family.missing (v : Family a p h T) (hx : x < radix h * radix h)
    (empty : a (sector p (radix h) (x/radix h+1)) = 0)
    (write : Raised a b (sector p (radix h) (x/radix h+1)) (x%radix h))
    (up : Tree c (sector p (radix h) 0) h (insert (x/radix h) (summary (radix h) T)))
    (keep : Apart b c (sector p (radix h) 0) h) :
    Family c p h (insert x T) := by
  have hb := radix_pos h
  have other := write.apart h
  have ok := v.parts _ (hi_lt hx)
  constructor
  · rw [summary_insert hb]
    exact up
  intro i hi
  have goal := keep.neighbor (j := i+1) (Nat.succ_ne_zero _).symm
  rcases eq_or_ne i (x/radix h) with rfl|ne
  · rw [bucket_insert_same hb]
    exact (ok.still (Nat.mod_lt _ hb) write (.inr (.inl empty))).transport goal
  rw [bucket_insert_ne hb T ne]
  exact ((v.parts _ hi).transport (other.neighbor (j:=i+1) (by omega))).transport goal

theorem Family.nonempty (v : Family a p h T) (hx : x < radix h * radix h)
    (nz : a (sector p (radix h) (x/radix h+1)) ≠ 0) :
    (bucket (radix h) T (x/radix h)).Nonempty :=
  ⟨_,(v.parts _ (hi_lt hx)).head.low nz⟩

theorem Family.rise (v : Family a p h T) (_hx : x < radix h * radix h)
    (write : Raised a b (sector p (radix h) (x/radix h+1)) (x%radix h)) :
    Tree b (sector p (radix h) 0) h (summary (radix h) T) :=
  v.summaryTree.transport ((write.apart h).neighbor (j:=0) (Nat.succ_ne_zero _))

theorem Tree.extend (v : Tree a p (h+1) S) (hx : x < radix (h+1)) (w : Raised a b p x)
    (nz : a p ≠ 0) (ne : a p ≠ x+1)
    (eq : b p = c p ∧ b (p+1) = c (p+1))
    (y : Family c p h (insert (forwarded (a p) x) (cut S (a p)))) :
    Tree c p (h+1) (insert x S) := by
  obtain ⟨head,_,_,cutEq⟩ := v.toCluster hx w nz ne
  apply Tree.node (head.transport eq.1 eq.2)
  rw [← eq.1,cutEq]
  exact y

theorem Apart.chain (x : Apart a b (sector p (radix h) i) h)
    (y : Apart b c (sector p (radix h) 0) h) :
    a p = c p ∧ a (p+1) = c (p+1) :=
  ⟨x.extrema.1.trans y.extrema.1,x.extrema.2.trans y.extrema.2⟩

end GMP.Search.VEB

