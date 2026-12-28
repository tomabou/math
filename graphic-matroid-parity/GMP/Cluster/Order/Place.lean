import GMP.Cluster.Order.Code

/-!
# The descending invariant

At each processed fork the two placements are permanent. Uniqueness
of the parent excludes collisions with previous writes, including
writes to lower, as yet unvisited, nodes.
-/

namespace GMP.Cluster.Order

open GMP.Cost GMP.Shell GMP.Cluster.Rake

def onLeft (p : Journal) (i : ℕ) (u : Node) :=
  placed (p (p i).left).code i (u.depth+1) u.first

def onRight (p : Journal) (i : ℕ) (u : Node) :=
  placed (p (p i).right).code i (u.depth+1) (onLeft p i u).past

def pair (p : Journal) (m : Table) (i : ℕ) : Job :=
  ((p i).left,(p i).right,onLeft p i (atNode m i),onRight p i (atNode m i))

def writePair (p : Journal) (m : Table) (i : ℕ) :=
  (m.setIfInBounds (p i).left (onLeft p i (atNode m i))).setIfInBounds
    (p i).right (onRight p i (atNode m i))

structure Children (p : Journal) (m : Table) (i : ℕ) : Prop where
  left : atNode m (p i).left = onLeft p i (atNode m i)
  right : atNode m (p i).right = onRight p i (atNode m i)

structure Ready (N : ℕ) (p : Journal) (m : Table) (b : ℕ) : Prop where
  size : m.size = limit N+1
  null : atNode m 0 = nullNode
  root : atNode m (limit N) = placed (p (limit N)).code 0 0 1
  children : ∀ i, N < i → i ≤ limit N → b < i → Children p m i

structure Source (N H : ℕ) (f : Shape) (p : Journal) (s : Rake.State) : Prop where
  tree : Complete N H f p
  read : ∀ i, Valid (limit N) i → draft s i = (p i).code

variable {N H i j b : ℕ} {p : Journal} {m : Table} {f : Shape} {s : Rake.State}

theorem writePair_size (p : Journal) (m : Table) (i : ℕ) :
    (writePair p m i).size = m.size := by simp [writePair]

theorem writePair_else (m : Table) (ne : ¬ (p i).owns j) :
    atNode (writePair p m i) j = atNode m j := by
  have a : (p i).left ≠ j := (ne <| .inl ·)
  have b : (p i).right ≠ j := (ne <| .inr ·)
  simp [atNode,writePair,a,b]

theorem writePair_hits (hi : i < m.size) (q : Fork i p) :
    Children p (writePair p m i) i := by
  have a := q.left.2.trans hi
  have b := q.right.2.trans hi
  have ne := q.distinct.symm
  have stay := writePair_else (i := i) (j := i) (p := p) m
    (fun own => own.elim q.left.2.ne q.right.2.ne)
  constructor <;> rw [stay] <;>
    simp [atNode,writePair,a,b,ne]

theorem Ready.leaf (h : Ready N p m (b+1)) (low : b+1 ≤ N) :
    Ready N p m b :=
  ⟨h.size,h.null,h.root,fun _ a c _ => h.children _ a c (low.trans_lt a)⟩

theorem Ready.advance (h : Ready N p m (b+1)) (d : Complete N H f p)
    (lt : N < b+1) (hi : b+1 ≤ limit N) :
    Ready N p (writePair p m (b+1)) b := by
  let i := b+1
  have q := d.catalog.fork i lt hi
  have prev (j : ℕ) (ge : i ≤ j) : atNode (writePair p m i) j = atNode m j :=
    writePair_else m (fun own => own.elim (q.left.2.trans_le ge).ne (q.right.2.trans_le ge).ne)
  have vi : Valid (limit N) i := ⟨Nat.succ_pos _,hi⟩
  have same := writePair_else (p := p) (i := i) (j := 0) m
    (fun own => own.elim q.left.1.ne' q.right.1.ne')
  refine ⟨(writePair_size ..).trans h.size,same.trans h.null,
    (prev _ hi).trans h.root,?_⟩
  intro j gt upper after
  rcases (show i ≤ j from after).eq_or_lt with eq|less
  · subst j
    exact writePair_hits (by rw [h.size]; exact Nat.lt_succ_of_le hi) q
  have vj : Valid (limit N) j := ⟨(Nat.zero_le _).trans_lt gt,upper⟩
  have child (x : ℕ) (pos : 0 < x) (own : (p j).owns x) :
      atNode (writePair p m i) x = atNode m x :=
    writePair_else m (fun dup => less.ne (d.catalog.unique _ vi _ vj _ pos dup own))
  have q' := d.catalog.fork j gt upper
  have old := h.children j gt upper less
  change Children p (writePair p m i) j
  constructor
  · rw [prev j less.le,child _ q'.left.1 (.inl rfl),old.left]
  rw [prev j less.le,child _ q'.right.1 (.inr rfl),old.right]

end GMP.Cluster.Order
