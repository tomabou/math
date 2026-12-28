import GMP.Cluster.Series

/-!
# Pending intervals in the degree reduction

For each old vertex, an attachment node is followed by the vertex
itself in preorder. A pending interval [i,q) is split into the child
forest [i+1,high[i]) and the sibling forest [high[i],q). Empty forests
need no record. The pending intervals occupy their own first positions,
so the work array needs just one record per input vertex.
-/

namespace GMP.Cluster.Comb

open GMP.Reduction.ArrayCode

abbrev Entry := ℕ × ℕ
abbrev Book := Array Entry

def ticket (t : Book) (i : ℕ) := t[i]?.getD (0,0)
def stop (t : Book) (i : ℕ) := (ticket t i).2

def branchId (i : ℕ) := 2*i+3
def oldId (i : ℕ) := 2*i+4

structure Block (n : ℕ) (a : Array ℕ) (i q : ℕ) : Prop where
  positive : i < q
  limit : q ≤ n
  closed : ∀ x, i ≤ x → x < q → load a x ≤ q

structure Queue (n : ℕ) (a : Array ℕ) (t : Book) (i : ℕ) : Prop where
  front : i < n → 0 < stop t i
  entry : ∀ j, i ≤ j → j < n → 0 < stop t j →
    Block n a j (stop t j) ∧
    (∀ k, j < k → k < stop t j → stop t k = 0) ∧
    (stop t j < n → 0 < stop t (stop t j))

structure Issued (n : ℕ) (a : Array ℕ) (t : Book) (i : ℕ) : Prop where
  lower : load a i ≤ stop t i
  upper : stop t i ≤ n
  children : i+1 < load a i → ticket t (i+1) = (oldId i,load a i)
  siblings : load a i < stop t i → ticket t (load a i) = (branchId i,stop t i)

structure Progress (n : ℕ) (a : Array ℕ) (i : ℕ) (t : Book) : Prop where
  size : t.size = n
  first : 0 < n → ticket t 0 = (2,n)
  done : ∀ j < i, Issued n a t j
  queue : Queue n a t i

variable {n i q : ℕ} {a : Array ℕ} {t u : Book}

theorem Queue.trim (p : Queue n a t i) (hi : i < n) : Queue n a t (stop t i) := by
  obtain ⟨blk,_,next⟩ := p.entry i le_rfl hi (p.front hi)
  exact ⟨next,fun j hj => p.entry j (blk.positive.le.trans hj)⟩

theorem Queue.transfer (p : Queue n a t i) (eq : ∀ j, i ≤ j → ticket u j = ticket t j) :
    Queue n a u i := by
  have same (j) (le : i ≤ j) : stop u j = stop t j := congrArg Prod.snd (eq _ le)
  refine ⟨fun hi => (same i le_rfl).symm ▸ p.front hi,?_⟩
  intro j hj lt present
  rw [same j hj] at present ⊢
  obtain ⟨blk,skip,next⟩ := p.entry j hj lt present
  refine ⟨blk,?_,?_⟩
  · intro k hk top
    rw [same _ (hj.trans hk.le)]
    exact skip k hk top
  rw [same _ (hj.trans blk.positive.le)]
  exact next

theorem Queue.prepend (p : Queue n a t q) (blk : Block n a i q)
    (head : stop t i = q) (empty : ∀ j, i < j → j < q → stop t j = 0) :
    Queue n a t i := by
  refine ⟨fun _ => by rw [head]; exact (Nat.zero_le i).trans_lt blk.positive,?_⟩
  intro j hj lt present
  rcases hj.eq_or_lt with rfl|after
  · rw [head]
    exact ⟨blk,empty,p.front⟩
  by_cases outside : q ≤ j
  · exact p.entry j outside lt present
  exact (present.ne' (empty _ after (not_le.mp outside))).elim

theorem Issued.transfer (p : Issued n a t i) (h : Series n a) (hi : i < n)
    (same : ∀ j, 0 < stop t j → ticket u j = ticket t j) : Issued n a u i := by
  have pos := (Nat.zero_le _).trans_lt (h.low i hi)
  have eq : stop u i = stop t i := congrArg Prod.snd (same i (pos.trans_le p.lower))
  constructor
  · rw [eq]; exact p.lower
  · rw [eq]; exact p.upper
  · intro more
    have ok := p.children more
    exact (same _ (by rw [stop,ok]; exact pos)).trans ok
  rw [eq]
  intro more
  have ok := p.siblings more
  exact (same _ (by rw [stop,ok]; exact pos.trans_le p.lower)).trans ok

theorem Progress.tail (p : Progress n a i t) (hi : i < n) :
    Block n a i (stop t i) ∧
    (∀ k, i < k → k < stop t i → stop t k = 0) :=
  let h := p.queue.entry i le_rfl hi (p.queue.front hi)
  ⟨h.1,h.2.1⟩

theorem ticket_store (t : Book) (i j : ℕ) (v : Entry) (hi : i < t.size) :
    ticket (t.setIfInBounds i v) j = if i = j then v else ticket t j := by
  simp only [ticket,Array.getElem?_setIfInBounds,hi,ite_true]
  split <;> rfl

end GMP.Cluster.Comb
