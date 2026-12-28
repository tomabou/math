import GMP.Time.Search.VEBMinimum

/-!
# A family of clusters, excluding the extremum cells
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

structure Family (a : ℕ → ℕ) (p h : ℕ) (T : Set ℕ) : Prop where
  summaryTree : Tree a (sector p (radix h) 0) h (summary (radix h) T)
  parts : ∀ i < radix h, Tree a (sector p (radix h) (i+1)) h (bucket (radix h) T i)

structure Raised (a c : ℕ → ℕ) (p x : ℕ) : Prop where
  lo : c p = newLow (a p) x
  hi : c (p+1) = max (a (p+1)) (x+1)
  unchanged : ∀ i, i ≠ p → i ≠ p+1 → a i = c i

variable {a c : ℕ → ℕ} {p h x i : ℕ} {S T : Set ℕ}

theorem Tree.family (v : Tree a p (h+1) S) : Family a p h (cut S (a p)) := by
  rw [Tree] at v
  exact ⟨v.2.1,v.2.2⟩

theorem Tree.node (u : Head a p (radix (h+1)) S) (v : Family a p h (cut S (a p))) :
    Tree a p (h+1) S :=
  ⟨u,v.summaryTree,v.parts⟩

theorem Raised.apart (v : Raised a c p x) (h : ℕ) : Apart a c p h := by
  have b := room h
  exact fun i n => v.unchanged i (by unfold Within at n; omega) (by unfold Within at n; omega)

theorem Raised.digits (v : Raised a c p x) (h i : ℕ) :
    EqualOn a c (sector p (radix h) i) h := by
  intro j jv
  have le := (lower ..).trans jv.1
  exact v.unchanged j (by omega) (by omega)

theorem Raised.family (v : Raised a c p x) (q : Family a p h T) : Family c p h T :=
  ⟨q.summaryTree.transport (v.digits h _),fun i hi => (q.parts i hi).transport (v.digits h _)⟩

theorem Tree.still (v : Tree a p h S) (hx : x < radix h) (r : Raised a c p x)
    (stop : h = 0 ∨ a p = 0 ∨ a p = x+1) : Tree c p h (insert x S) := by
  have head := v.head.grow hx r.lo r.hi
  cases h with
  | zero => exact head
  | succ h =>
    apply Tree.node head
    rw [r.lo,v.head.unchanged (stop.resolve_left (Nat.succ_ne_zero _))]
    exact r.family v.family

theorem Tree.toCluster (v : Tree a p (h+1) S) (hx : x < radix (h+1))
    (r : Raised a c p x) (nz : a p ≠ 0) (ne : a p ≠ x+1) :
    let z := forwarded (a p) x
    Head c p (radix (h+1)) (insert x S) ∧ Family c p h (cut S (a p)) ∧
    z < radix h * radix h ∧ cut (insert x S) (c p) = insert z (cut S (a p)) := by
  exact ⟨v.head.grow hx r.lo r.hi,r.family v.family,v.head.forwards_lt nz hx,
    by rw [r.lo,v.head.forwards nz ne]⟩

theorem Family.occupied (v : Family a p h T) (_hx : x < radix h * radix h)
    (filled : bucket (radix h) T (x / radix h) |>.Nonempty)
    (sub : Tree c (sector p (radix h) (x/radix h+1)) h
      (insert (x%radix h) (bucket (radix h) T (x/radix h))))
    (same : Apart a c (sector p (radix h) (x/radix h+1)) h) :
    Family c p h (insert x T) := by
  have hb := radix_pos h
  constructor
  · rw [summary_insert hb,Set.insert_eq_of_mem (show x/radix h ∈ summary (radix h) T from filled)]
    exact v.summaryTree.transport (same.neighbor (j:=0) (Nat.succ_ne_zero _))
  intro i hi
  rcases eq_or_ne i (x/radix h) with rfl|ne
  · rw [bucket_insert_same hb]
    exact sub
  rw [bucket_insert_ne hb T ne]
  exact (v.parts _ hi).transport (same.neighbor (by omega))

end GMP.Search.VEB

