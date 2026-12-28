import GMP.Time.Search.Codec

/-!
# Addressing rows of the incidence table

The radix is twice one plus the number of children. A row stores
exactly B^5 * 8192 Boolean pairs. Some addresses are unused. All
are filled, so the work for even those cells is included.
-/

namespace GMP.Search.Indexing.Codec

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {T : Type} (u : Codec T)

def address (z : ℕ × ℕ × T) :=
  Cost.bind (u.size z.1) fun n =>
  Cost.bind (u.rank (z.1,z.2.2)) fun a =>
  push (n,z.2.1,a)

def coordinates (z : ℕ × ℕ) :=
  Cost.bind (u.size z.1) fun n =>
  Cost.bind (pop (n,z.2)) fun a =>
  Cost.bind (u.unrank (z.1,a.2)) fun t =>
  ret (a.1,t)

def bound (z : ℕ × ℕ) :=
  Cost.bind (u.size z.1) fun n => Cost.mul z.2 n

theorem address_expr : Expr Bit u.address := by
  unfold address
  certify_cost [u.sized,u.ranked,exprPush]

theorem coordinates_expr : Expr Bit u.coordinates := by
  unfold coordinates
  apply letExpr
  · certify_cost [u.sized]
  apply letExpr
  · certify_cost [exprPop]
  apply letExpr
  · certify_cost [u.unranked]
  exact .value (.pair .index u.scalar) (.pair (.fst (.snd (.fst .arg))) (.snd .arg))

theorem bound_expr : Expr Bit u.bound := by
  unfold bound
  certify_cost [u.sized]

theorem address_spec {b i r : ℕ} {t : T} (hb : 0 < b) (hi : i < r) (ht : u.valid b t) :
    let a := u.address (b,i,t)
    a.1 < (u.bound (b,r)).1 ∧ (u.coordinates (b,a.1)).1 = (i,t) := by
  have h := u.range _ _ hb ht
  obtain ⟨q,f⟩ := pop_push (q := i) h
  simp only [address,coordinates,Cost.bind,push_eq,pop_eq,ret,q,f,u.inverse _ _ hb ht]
  exact ⟨push_range hi h,trivial⟩

theorem address_le (b i : ℕ) (t : T) : (u.address (b,i,t)).2 ≤ 2*u.work+5 := by
  have := u.size_le b
  have := u.rank_le (b,t)
  simp only [address,Cost.bind,push_eq]
  omega

theorem coordinates_le (b j : ℕ) : (u.coordinates (b,j)).2 ≤ 2*u.work+7 := by
  have := u.size_le b
  have := u.unrank_le (b,j%(u.size b).1)
  simp only [coordinates,Cost.bind,pop_eq,ret]
  omega

theorem coordinates_spec {b j r : ℕ} (hb : 0 < b) (hj : j < (u.bound (b,r)).1) :
    let z := u.coordinates (b,j)
    z.1.1 < r ∧ u.valid b z.1.2 := by
  obtain ⟨first,last⟩ := pop_range (n := r) (b := (u.size b).1) hj
  exact ⟨first,u.legal _ _ hb last⟩

theorem bound_le (b r : ℕ) : (u.bound (b,r)).2 ≤ u.work+2 := by
  have := u.size_le b
  simp only [bound,Cost.bind,Cost.mul]
  omega

end GMP.Search.Indexing.Codec

namespace GMP.Search.Geometry

open GMP.Cost GMP.Queries.Digit GMP.Cluster GMP.Search.Indexing

def quadIndex : Codec Four := .product .radix (.product .radix (.product .radix .radix))

def rowIndex : Codec Pattern := .product quadIndex (.fixed 2048 (by decide))

def colIndex : Codec TypeId := .product .radix (.fixed 4 (by decide))

def firstIndex := rowIndex.product colIndex

theorem base_pos (d : ℕ) : 0 < base d := Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos _)

theorem fits.valid {d : ℕ} {y : Pattern} (h : fits d y) : rowIndex.valid (base d) y :=
  ⟨⟨h.1 _ (.inl rfl),h.1 _ (.inr (.inl rfl)),h.1 _ (.inr (.inr (.inl rfl))),
    h.1 _ (.inr (.inr (.inr rfl)))⟩,h.2⟩

theorem proper.valid {d : ℕ} {k : TypeId} (h : proper d k) : colIndex.valid (base d) k :=
  ⟨show k.1 < base d by have := h.1; unfold base; omega,h.2⟩

theorem rowIndex_size (b : ℕ) : (rowIndex.size b).1 = b^4 * 2048 := by
  change b*(b*(b*b))*2048 = _
  ring

theorem colIndex_size (b : ℕ) : (colIndex.size b).1 = b*4 := rfl

theorem firstIndex_size (b : ℕ) : (firstIndex.size b).1 = b^5 * 8192 := by
  change (rowIndex.size b).1 * (colIndex.size b).1 = _
  rw [rowIndex_size,colIndex_size]
  ring

theorem firstIndex_work : firstIndex.work = 88 := rfl

end GMP.Search.Geometry

