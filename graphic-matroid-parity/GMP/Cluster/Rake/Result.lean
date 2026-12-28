import GMP.Cluster.Rake.Create

/-!
# Shape, width and merge certificates from the physical chart
-/

namespace GMP.Cluster.Rake

open GMP.Cost GMP.Reduction.ArrayCode

structure Expanded (n : ℕ) (high : ℕ → ℕ) (x : Output) : Prop where
  count : x.1.1 = n
  base : Base (2*n+1) (shapeOf x.1)
  read : ∀ i < n, load x.1.2.1 i = high i
  plan : Plan (2*n+1) (rounds n) (shapeOf x.1) x.2

theorem expand_spec {n : ℕ} {high : ℕ → ℕ} {d : Comb.Data}
    (count : d.1 = n) (tree : Rooted (2*n+2) (Comb.shape n d.2.1 d.2.2))
    (get : ∀ i < n, load d.2.1 i = high i) :
    Expanded n high (d,(create d).1) ∧
      (create d).2 ≤ 1400*(n+1)*(Time.width n+1) := by
  subst n
  have h : Base (2*d.1+1) (shapeOf d) := ⟨tree,rfl,rfl⟩
  obtain ⟨valid,cost⟩ := create_spec d h
  exact ⟨⟨rfl,h,get,valid⟩,cost⟩

theorem build_spec {n : ℕ} {a : Array Tree.Row} {high : ℕ → ℕ}
    (h : Tree.Sorted n a high) :
    let z := build (n,a)
    Expanded n high z.1 ∧ z.2 ≤ 1500*(n+1)*(Time.width n+1) + 6*a.size := by
  obtain ⟨count,tree,get,c₀⟩ := Comb.setup_spec h
  obtain ⟨result,c₁⟩ := expand_spec count tree get
  simp only [build,Cost.bind,keep]
  exact ⟨result,by nlinarith⟩

end GMP.Cluster.Rake
