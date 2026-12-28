import GMP.Terrain.Regions

/-!
# The geometric context for all three consumers
-/

namespace GMP.Terrain

open GMP.Cost GMP.Panels

def regionCost (n m : ℕ) := 3400*(n+1)*(Time.width n+1)+24*Tree.capacity n m

def stageCost (n m c : ℕ) :=
  52 + 57*n + 224*m + c*(n+1) + 3*regionCost n m + 6

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {b : Array Tree.Row} {high : ℕ → ℕ} {P : Tour.Points}

theorem regions_eq (b : Array Tree.Row) (n : ℕ) :
    let t := Cluster.setup (n,b)
    regions (n,b) = ((t.1,t.1,t.1),3*t.2+4) := by
  simp only [regions,Near.Fixed.both,Cost.bind,ret,Prod.mk.injEq,true_and]
  omega

theorem stage_spec : ∃ c, ∀ {n m} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {b : Array Tree.Row} {high : ℕ → ℕ} {P : Tour.Points},
    UMP.Independent G.matrix s → Tree.Chart G s b → Tree.Sorted n b high →
    (∃ rot, Tour.Realizes G (Tour.chartOn b) rot (Tour.rankAt P)) →
    let y := stage (b,Tree.board G s)
    ∃ u cs, y.1 = (u,cs,cs,cs) ∧ Near.Contact.Context G s b u cs P ∧
      y.2 ≤ stageCost n m c := by
  obtain ⟨c,restored⟩ := restore_spec
  refine ⟨c,?_⟩
  intro n m G s b high P hs chart sorted order
  obtain ⟨left,_,fee⟩ := Tree.index_spec ((G.feasible_iff_independent s).mpr hs)
  obtain ⟨named,price⟩ := restored hs chart sorted
  obtain ⟨ready,bill⟩ := Cluster.setup_spec sorted chart.null
  have station := Cluster.station sorted chart.null
  rw [chart.size] at bill
  have dim : (Tree.board G s).1.1 = n := rfl
  simp only [stage,traversalMap,Cost.bind,frame,Reduction.ArrayCode.keep,assemble,left,dim,regions_eq]
  refine ⟨_,_,rfl,⟨rfl,named,station,ready,order⟩,?_⟩
  unfold stageCost regionCost
  omega

end GMP.Terrain
