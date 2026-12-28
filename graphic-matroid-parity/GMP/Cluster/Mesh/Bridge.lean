import GMP.Cluster.Mesh.Values

/-!
# Recovering the chart from the expanded tree

The designated vertex of rank i has number 2i+4. Its entering edge
has slot 2i+3 and subtree ending just before the next sibling fork.
-/

namespace GMP.Cluster.Mesh

open GMP.Cluster.Order GMP.Reduction.ArrayCode GMP.Cluster.Comb

structure Bridge (n : ℕ) (a : Array Tree.Row) (high : ℕ → ℕ) (p : Rake.Journal)
    (d : Rake.Output) (t : Order.Output) (s : Store) : Prop where
  sorted : Tree.Sorted n a high
  null : Tree.row a 0 = Tree.blank
  expanded : Rake.Expanded n high d
  order : Arranged (2*n+1) (Rake.rounds n) (Rake.shapeOf d.1) p t
  stored : Stored (a,d.1,t) s.1

variable {n i j e : ℕ} {a : Array Tree.Row} {high : ℕ → ℕ} {p : Rake.Journal}
  {d : Rake.Output} {t : Order.Output} {s : Store}

theorem Bridge.realized (h : Bridge n a high p d t s) :
    Realized (2*n+1) (Rake.shapeOf d.1) t.2.1 s := by
  have perm := h.order.tree.perm
  have zero : rank t.2.1 0 = 0 := by rw [rank,h.order.tree.placed.null]; rfl
  have len := h.order.leaves
  refine ⟨h.expanded.base,perm,zero,?_,?_,?_⟩
  · rw [cut,h.stored.sides 0 (Nat.zero_le _)]
    rfl
  · intro i hi
    have upper := (perm.maps i hi).2.trans_eq len.symm
    have nz := Nat.ne_of_gt (perm.maps i hi).1
    rw [cut,h.stored.sides _ upper,interval,ite_eq_right nz,h.order.inverse.get i hi]
  intro x hx
  have up := hx.2.trans_eq (congrArg Nat.succ len.symm)
  exact h.stored.ports x up

theorem Bridge.dummy (h : Bridge n a high p d t s) : (leaf s 0).1 = rank t.2.1 1 :=
  h.stored.names 0 (Nat.zero_le _)

theorem Bridge.active (h : Bridge n a high p d t s) (yes : (Tree.row a e).1 = true) :
    ∃ i < n, Tree.row a e = (true,i,high i) ∧
      (leaf s e).1 = rank t.2.1 (branchId i) := by
  obtain ⟨i,hi,eq⟩ := h.sorted.active e yes
  have nz : e ≠ 0 := by rintro rfl; simp [h.null,Tree.blank] at yes
  obtain ⟨j,lt,found⟩ := h.sorted.starts i hi
  have bound := (h.sorted.distinct i hi e j eq found).trans_lt lt
  refine ⟨i,hi,eq,?_⟩
  change load s.1.1 e = _
  rw [h.stored.names e bound.le]
  simp [address,nz,eq]

theorem slot_valid (hi : i < n) : Valid (2*n+1) (branchId i) := by
  unfold Valid branchId
  omega

theorem Bridge.selected (h : Bridge n a high p d t s) (yes : (Tree.row a e).1 = true) :
    Valid (2*n+1) (leaf s e).1 := by
  obtain ⟨i,hi,_,eq⟩ := h.active yes
  rw [eq]
  exact h.realized.perm.maps _ (slot_valid hi)

theorem point (s : Store) (hi : i < n) : Valid (2*n+2) (vertex s i).1 := by
  change Valid _ (2*i+4)
  unfold Valid
  omega

theorem Bridge.unused (h : Bridge n a high p d t s) (hi : i < n) (hj : j < n) :
    (path s (leaf s 0).1 (vertex s i).1 (vertex s j).1).1 = false := by
  have v : Valid (2*n+1) 1 := ⟨le_rfl,by omega⟩
  rw [Bool.eq_false_iff,ne_eq,h.dummy,(path_spec ..).1,h.realized.sides 1 v]
  have final : (Rake.shapeOf d.1 (1+1)).past = branchId n := by
    rw [Rake.shapeOf,h.expanded.count]
    simp [shape,Cell.past]
  rw [final]
  change ¬ ¬ (inside (2,2*n+3) (2*i+4) ↔ inside (2,2*n+3) (2*j+4))
  simp only [inside]
  omega

theorem Bridge.position (h : Bridge n a high p d t s)
    (yes : (Tree.row a e).1 = true) (_hi : i < n) (_hj : j < n) :
    ((path s (leaf s e).1 (vertex s i).1 (vertex s j).1).1 = true ↔
      Tree.crosses (Tree.row a e).2 i j) := by
  obtain ⟨l,hl,eq,get⟩ := h.active yes
  rw [get,(path_spec ..).1,h.realized.sides _ (slot_valid hl),eq]
  have finish : (Rake.shapeOf d.1 (branchId l+1)).past = branchId (high l) := by
    rw [Rake.shapeOf,show branchId l+1 = oldId l from rfl,old,← h.expanded.read l hl]
    rfl
  rw [finish]
  change (¬ (inside (2*l+4,2*high l+3) (2*i+4) ↔
    inside (2*l+4,2*high l+3) (2*j+4))) ↔ Tree.crosses (l,high l) i j
  simp only [inside,Tree.crosses,Tree.inside]
  omega

end GMP.Cluster.Mesh
