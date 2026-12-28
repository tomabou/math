import GMP.Time.Search.AtlasDirectory

/-!
# One predecessor overwrite on a nonempty interval
-/

namespace GMP.Search.Atlas.Fast

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Parcel
variable {n t d : ℕ} {f : Directory} {v : Group} {b : VEB.Index}
variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

structure Writes (s : Store) (N K H : ℕ) (v : Group) : Prop where
  layout : GMP.Near.Physical s N K H
  valid : ∀ j < 5, Good s K (part v j)

namespace Writes

variable (g : Writes s N K H v)
include g

theorem lt (q : t < 10) (n : ℕ) :
    ∀ u ∈ (enter s n v t).toList, u.1 < VEB.radix (VEB.layers N) := by
  intro u h
  have x := mem_claims.mp (show u ∈ claims s n v 10 by
    apply List.mem_filterMap.mpr
    refine ⟨t,List.mem_range.mpr q,?_⟩
    exact Option.mem_toList.mp h)
  obtain ⟨i,j,_,r⟩ := x
  have m := g.valid i j
  exact (m.range g.layout (r.self g.layout m).1).2.trans_lt (VEB.enough g.layout.positive)

theorem patch_spec (q : t < 10) (m : VEB.Maps b (VEB.layers N) f) (n : ℕ) :
    ∃ y d, patch (t,(s,n,v),b) = (((s,n,v),y),d) ∧
      VEB.Maps y (VEB.layers N) ((enter s n v t).toList.foldl amend f) ∧
      d ≤ 207+369*VEB.layers N := by
  obtain ⟨d,e,c⟩ := read_bounds s n v t
  have v' := g.lt q n
  simp only [patch,Cost.bind,e,enter] at v' ⊢
  simp only [Cost.lt,Cost.branch,decide_eq_true_eq]
  generalize interval s (part v (t/2)) (t%2) = r at v' ⊢
  by_cases w : r.1 < r.2
  · simp only [ite_eq_left w,Option.toList_some,List.foldl_cons,List.foldl_nil,
      Cost.frame] at v' ⊢
    obtain ⟨z,h⟩ := VEB.put_spec m (v' _ List.mem_cons_self)
    exact ⟨_,_,rfl,z,by omega⟩
  simp only [ite_eq_right w,ret,Option.toList_none,List.foldl_nil]
  exact ⟨_,_,rfl,m,by omega⟩

end Writes

end GMP.Search.Atlas.Fast

