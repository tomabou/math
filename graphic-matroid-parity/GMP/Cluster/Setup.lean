import GMP.Cluster.Build
import GMP.Cluster.Restrict

/-!
# Correctness and price of the cluster setup

Every table read by the region, incidence and ancestor queries
is built from the same chart via checked scalar operations.
-/

namespace GMP.Cluster

open GMP.Cost

variable {n : ℕ} {rows : Array Tree.Row} {high : ℕ → ℕ} {p : Rake.Journal}
  {d : Rake.Output} {a : Mesh} {t : Order.Output}

theorem finish (h : Tree.Sorted n rows high) (null : Tree.row rows 0 = Tree.blank)
    (e : Rake.Expanded n high d)
    (o : Order.Arranged (2*n+1) (Rake.rounds n) (Rake.shapeOf d.1) p t)
    (m : Mesh.Stored (rows,d.1,t) a) :
    let z := Inorder.build (n,t)
    Prepared n rows (assemble a t z.1) (Rake.rounds n) ∧
      z.2 ≤ 1300*(n+1)*(Time.width n+1) := by
  have b : Mesh.Bridge n rows high p d t (assemble a t (Inorder.build (n,t)).1) :=
    ⟨h,null,e,o,m⟩
  obtain ⟨index,cost⟩ := Inorder.build_spec (o.size.trans (node_count n)) b.permutation
  exact ⟨b.prepared index,cost⟩

theorem mesh_spec (h : Tree.Sorted n rows high) (null : Tree.row rows 0 = Tree.blank)
    (e : Rake.Expanded n high d)
    (o : Order.Arranged (2*n+1) (Rake.rounds n) (Rake.shapeOf d.1) p t) :
    let a := Mesh.setup (rows,d.1,t)
    let z := Inorder.build (n,t)
    Prepared n rows (assemble a.1 t z.1) (Rake.rounds n) ∧
      a.2+z.2 ≤ 1700*(n+1)*(Time.width n+1) + 18*rows.size := by
  obtain ⟨m,c⟩ := Mesh.setup_spec (rows,d.1,t)
  obtain ⟨ok,c'⟩ := finish h null e o m
  rw [o.leaves] at c
  exact ⟨ok,by nlinarith⟩

theorem setup_spec (h : Tree.Sorted n rows high) (null : Tree.row rows 0 = Tree.blank) :
    let z := setup (n,rows)
    Prepared n rows z.1 (Rake.rounds n) ∧
      z.2 ≤ 3400*(n+1)*(Time.width n+1) + 24*rows.size := by
  obtain ⟨exp,c₁⟩ := Rake.build_spec h
  obtain ⟨⟨p,ord⟩,c₂⟩ := Order.setup_spec exp
  obtain ⟨done,c₃⟩ := mesh_spec h null exp ord
  simp only [setup,pipeline,Cost.bind,ret]
  exact ⟨done,by nlinarith⟩

end GMP.Cluster
