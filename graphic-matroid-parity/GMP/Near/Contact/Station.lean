import GMP.Cluster.Setup

/-!
# The extra vertex of the completed graphic basis

Vertex two in the expanded tree represents the common station.
It is on the dummy side together with every original vertex.
It lies outside every actual selected interval.
-/

namespace GMP.Cluster

open GMP.Cluster.Order GMP.Reduction.ArrayCode GMP.Cluster.Comb

structure Station (n : ℕ) (a : Array Tree.Row) (s : Store) : Prop where
  start : inside (cut s (leaf s 0).1) 2
  dummy : ∀ i < n, inside (cut s (leaf s 0).1) (vertex s i).1
  outside : ∀ e, (Tree.row a e).1 = true → ¬ inside (cut s (leaf s e).1) 2
  inside : ∀ e, (Tree.row a e).1 = true → ∀ i < n,
    inside (cut s (leaf s e).1) (vertex s i).1 ↔ Tree.inside (Tree.row a e).2 i

variable {n i j e : ℕ} {a : Array Tree.Row} {high : ℕ → ℕ} {p : Rake.Journal}
  {d : Rake.Output} {t : Order.Output} {s : Store}

theorem Mesh.Bridge.station (h : Mesh.Bridge n a high p d t s) : Station n a s := by
  have v : Valid (2*n+1) 1 := ⟨le_rfl,by omega⟩
  have dummy : cut s (leaf s 0).1 = (2,2*n+3) := by
    rw [h.dummy,h.realized.sides 1 v]
    have final : (Rake.shapeOf d.1 (1+1)).past = branchId n := by
      rw [Rake.shapeOf,h.expanded.count]
      simp [shape,Cell.past]
    rw [final]
    rfl
  have selected (e) (yes : (Tree.row a e).1 = true) :
      ∃ l r, Tree.row a e = (true,l,r) ∧ cut s (leaf s e).1 = (2*l+4,2*r+3) := by
    obtain ⟨l,hl,eq,get⟩ := h.active yes
    refine ⟨l,high l,eq,?_⟩
    rw [get,h.realized.sides _ (Mesh.slot_valid hl)]
    have finish : (Rake.shapeOf d.1 (branchId l+1)).past = branchId (high l) := by
      rw [Rake.shapeOf,show branchId l+1 = oldId l from rfl,old,← h.expanded.read l hl]
      rfl
    rw [finish]
    rfl
  constructor
  · rw [dummy]
    change 2 ≤ 2 ∧ 2 < 2*n+3
    omega
  · intro i hi
    rw [dummy]
    change 2 ≤ 2*i+4 ∧ 2*i+4 < 2*n+3
    omega
  · intro e yes
    obtain ⟨l,r,_,get⟩ := selected e yes
    rw [get]
    change ¬ (2*l+4 ≤ 2 ∧ 2 < 2*r+3)
    omega
  intro e yes i hi
  obtain ⟨l,r,eq,get⟩ := selected e yes
  rw [get,eq]
  change (2*l+4 ≤ 2*i+4 ∧ 2*i+4 < 2*r+3) ↔ l ≤ i ∧ i < r
  omega

theorem station (h : Tree.Sorted n a high) (zero : Tree.row a 0 = Tree.blank) :
    Station n a (setup (n,a)).1 := by
  obtain ⟨exp,_⟩ := Rake.build_spec h
  obtain ⟨⟨p,ord⟩,_⟩ := Order.setup_spec exp
  obtain ⟨mesh,_⟩ := Mesh.setup_spec (a,(Rake.build (n,a)).1.1,
    (Order.setup (Rake.build (n,a)).1).1)
  exact Mesh.Bridge.station ⟨h,zero,exp,ord,mesh⟩

end GMP.Cluster
