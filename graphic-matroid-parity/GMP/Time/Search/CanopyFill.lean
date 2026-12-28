import GMP.Time.Search.CanopyTable

/-!
# Inserting a new vertex in logarithmic time
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

structure Filled (p : Tree) (h n : ℕ) (r : Row) (b : Book) : Prop where
  height : b.1 = h
  size : b.2.size = p.count*h+n
  old : ∀ i < p.count, ∀ t < h, b.2[i*h+t]? = some (p.path i t)
  new : ∀ t < n, b.2[p.count*h+t]? = some ((p.push r).path p.count t)

variable {p : Tree} {h n : ℕ} {r : Row} {b : Book} {s : Store}

theorem Filled.next (u : Filled p h n r b) :
    Filled p h (n+1) r (b.1,b.2.push ((p.push r).path p.count n)) := by
  refine ⟨u.height,?_,?_,?_⟩
  · simp only [Array.size_push,u.size,Nat.add_assoc]
  · intro i a t d
    have le := Nat.mul_le_mul_right h (show i+1 ≤ p.count from a)
    rw [Nat.succ_mul] at le
    simp only [Array.getElem?_push,u.size,ite_eq_right (show i*h+t ≠ p.count*h+n by omega)]
    exact u.old _ a _ d
  intro t d
  simp only [Array.getElem?_push,u.size]
  by_cases q : t = n
  · simp [q]
  rw [ite_eq_right (show p.count*h+t ≠ p.count*h+n by omega)]
  exact u.new _ (by omega)

theorem Filled.done (u : Filled p h h r b) (w : p.Closed) : Books (p.push r) h b := by
  refine ⟨u.height,?_,?_⟩
  · change b.2.size = (p.count+1)*h
    rw [Nat.succ_mul,u.size]
  intro i a t d
  change i < p.count+1 at a
  by_cases q : i = p.count
  · subst i; exact u.new _ d
  have v : i < p.count := by omega
  rw [Tree.path,Tree.push_up w v]
  exact u.old _ v _ d

theorem within (p : Tree) (r : Row) (w : p.Closed) (a : r.2.1.2 < p.count) (k : ℕ) :
    (p.push r).path p.count k < p.count := by
  induction k with
  | zero =>
    rw [Tree.path_zero,Tree.parent,Tree.added]
    exact a
  | succ k ih =>
    rw [Tree.path_succ,Tree.path,Tree.push_up w ih]
    exact w.up ih _

theorem Filled.jump (u : Filled p h n r b) (w : p.Closed) (a : r.2.1.2 < p.count)
    (d : n < h) :
    Canopy.jump (b,(p.push r).path p.count n,n) = ((p.push r).path p.count (n+1),5) := by
  have q := within p r w a n
  simp only [Canopy.jump,Cost.bind,Cost.mul,u.height,Cost.add,Cost.read,u.old _ q _ d,
    Option.getD_some]
  rw [Tree.path_succ]
  exact Prod.ext (Tree.push_up w q _).symm rfl

end GMP.Search.Canopy

