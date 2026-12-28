import GMP.Cluster.Rooted
import GMP.Cluster.Expand

/-!
# The binary attachment tree

Vertex one is the dummy leaf. Vertex two represents the super-root.
Every old preorder number i contributes a fork 2i+3 and a designated
vertex 2i+4. The incoming edge of the latter realizes precisely the
original interval. The incoming edge of a fork is new.
-/

namespace GMP.Cluster.Comb

open GMP.Reduction.ArrayCode

def shape (n : ℕ) (a : Array ℕ) (t : Book) (x : ℕ) : Cell :=
  if x = 1 then (0,2,0,branchId n) else
  if x = 2 then (1,if 0 < n then 3 else 0,0,branchId n) else
  let i := (x-3)/2
  let r := load a i
  if (x-3)%2 = 0 then
    ((ticket t i).1,oldId i,if r < stop t i then branchId r else 0,branchId (stop t i))
  else
    (branchId i,if i+1 < r then branchId (i+1) else 0,0,branchId r)

variable {n i : ℕ} {a : Array ℕ} {t : Book}

theorem fork (n : ℕ) (a : Array ℕ) (t : Book) (i : ℕ) :
    shape n a t (branchId i) =
      ((ticket t i).1,oldId i,if load a i < stop t i then branchId (load a i) else 0,
        branchId (stop t i)) := by
  simp [shape,branchId,show 2*i+3 ≠ 1 by omega,show 2*i+3 ≠ 2 by omega]

theorem old (n : ℕ) (a : Array ℕ) (t : Book) (i : ℕ) :
    shape n a t (oldId i) =
      (branchId i,if i+1 < load a i then branchId (i+1) else 0,0,branchId (load a i)) := by
  simp only [shape,show oldId i ≠ 1 by unfold oldId; omega,
    show oldId i ≠ 2 by unfold oldId; omega,
    show (oldId i-3)/2 = i by unfold oldId; omega,
    show (oldId i-3)%2 ≠ 0 by unfold oldId; omega,ite_false]

theorem cases_id {x : ℕ} (hx : Valid (2*n+2) x) :
    x = 1 ∨ x = 2 ∨ ∃ i < n, x = branchId i ∨ x = oldId i := by
  unfold Valid at hx
  by_cases small : x ≤ 2
  · omega
  exact .inr (.inr ⟨(x-3)/2,by omega,by unfold branchId oldId; omega⟩)

theorem bounds (h : Series n a) (p : Progress n a n t) (x : ℕ) (hx : Valid (2*n+2) x) :
    x < (shape n a t x).past ∧ (shape n a t x).past ≤ 2*n+2+1 := by
  rcases cases_id hx with rfl|rfl|⟨j,hj,rfl|rfl⟩
  · simp [shape,Cell.past,branchId]
  · simp [shape,Cell.past,branchId]
  · have low := (h.low j hj).trans_le (p.done j hj).lower
    have top := (p.done j hj).upper
    rw [fork]
    simp only [Cell.past,branchId]
    omega
  have low := h.low j hj
  have top := h.high j hj
  rw [old]
  simp only [Cell.past,oldId,branchId]
  omega

theorem fork_rule (h : Series n a) (p : Progress n a n t) (hi : i < n) :
    Rule (shape n a t) (branchId i) := by
  have s := p.done i hi
  have low := h.low i hi
  have top := s.lower
  have lt : branchId i + 1 < branchId (stop t i) := by unfold branchId; omega
  simp only [Rule,fork,Cell.left,Cell.right,Cell.past,
    show branchId i+1 = oldId i by rfl,old,Cell.parent]
  refine .inr ⟨by trivial,lt,by trivial,?_⟩
  rcases top.eq_or_lt with eq|more
  · simp [eq]
  right
  have place := s.siblings more
  have atEnd : stop t (load a i) = stop t i := by rw [stop,place]
  simp only [ite_eq_left more,fork,place,atEnd]
  exact ⟨by trivial,by unfold oldId branchId; omega,by unfold branchId; omega,by trivial,by trivial⟩

theorem old_rule (h : Series n a) (p : Progress n a n t) (hi : i < n) :
    Rule (shape n a t) (oldId i) := by
  have low := h.low i hi
  simp only [Rule,old,Cell.left,Cell.right,Cell.past,
    show oldId i+1 = branchId (i+1) by unfold branchId oldId; omega,
    fork,Cell.parent]
  by_cases more : i+1 < load a i
  · have place := (p.done i hi).children more
    have atEnd : stop t (i+1) = load a i := by rw [stop,place]
    simp only [ite_eq_left more,atEnd,place]
    exact .inr ⟨by trivial,by unfold branchId; omega,by trivial,.inl ⟨by trivial,by trivial⟩⟩
  have eq : load a i = i+1 := by omega
  simp [eq]

theorem rooted (h : Series n a) (p : Progress n a n t) : Rooted (2*n+2) (shape n a t) := by
  refine ⟨by omega,rfl,rfl,bounds h p,?_⟩
  intro x hx
  rcases cases_id hx with rfl|rfl|⟨j,hj,rfl|rfl⟩
  · exact .inr ⟨rfl,by change 1+1 < branchId n; unfold branchId; omega,rfl,.inl ⟨rfl,rfl⟩⟩
  · by_cases pos : 0 < n
    · have place := p.first pos
      have atEnd : stop t 0 = n := by rw [stop,place]
      have base : shape n a t 2 = (1,3,0,branchId n) := by simp [shape,pos]
      simp only [Rule,base,Cell.left,Cell.right,Cell.past,
        show 2+1 = branchId 0 from rfl,fork,Cell.parent,place,atEnd]
      exact .inr ⟨by trivial,by unfold branchId; omega,by trivial,.inl ⟨by trivial,by trivial⟩⟩
    have eq : n = 0 := by omega
    subst n
    exact .inl ⟨rfl,rfl,rfl⟩
  · exact fork_rule h p hj
  exact old_rule h p hj

end GMP.Cluster.Comb
