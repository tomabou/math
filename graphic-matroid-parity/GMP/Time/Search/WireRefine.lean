import GMP.Time.Search.WireOutput

/-!
# Which earlier leaf contains each child of a new split
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

variable {b : Site} {u : Pin} {q : Ink} {E : Pin → Prop}

structure Refines (a b : Site) extends Graft a b where
  fixed : ∀ i, b.tree.leaf i → a.tree.node i → a.tree.leaf i
  parent_leaf : ∀ i, a.created b i → a.tree.leaf (b.tree.parent i)
  child_leaf : ∀ i, a.created b i → b.tree.leaf i
  inside : ∀ i, a.created b i → ∀ x, regionAt b.board b.tree i x →
      regionAt a.board a.tree (b.tree.parent i) x

theorem refinement {w : Canopy.Plan} {M : Multiset ℕ} (g : Tiling a.board K H a.tree)
    (n : a.tree.leaf i) (z : Parcel.Balanced a.board K H (a.tree.shape i) M w.1) :
    a.Refines (a.expand i w) := by
  refine ⟨grow g.proper n w,?_,?_,?_,?_⟩
  · intro j v t
    rcases leaf_cases (v:=w) n.1 v with h|⟨s,_,rfl⟩
    · exact h.1
    have := t.2; omega
  · intro j v
    obtain ⟨r,c,rfl⟩ := (created_iff n.1).mp v
    simp only [expand,Canopy.Tree.parent,Canopy.Tree.entered _ _ _ c]
    exact n
  · intro j v
    obtain ⟨r,c,rfl⟩ := (created_iff n.1).mp v
    exact new_leaf n.1.2 c
  intro j v x
  obtain ⟨r,c,rfl⟩ := (created_iff n.1).mp v
  simp only [expand,new_region c,Canopy.Tree.parent,Canopy.Tree.entered _ _ _ c]
  exact z.inside r c x

namespace Prefix

variable (p : Prefix a b)
include p

theorem current (u : b.Current c) : a.Current c := by
  intro j n
  rw [← p.birth _ n.2]
  exact u _ (p.node n)

theorem held (n : a.tree.node i) : b.held q i ↔ a.held q i := by
  unfold Site.held markedAt Atlas.marked noted large
  rw [p.region n.2,p.board,p.place n.2]

theorem live (x : a.live u) : b.live u := by
  cases u with
  | pole => contradiction
  | port | gate => exact ⟨p.site.trans x.1,p.node x.2⟩
  | span => exact ⟨p.site.trans x.1,p.node x.2.1,(p.room x.2.1).mpr x.2.2⟩

theorem born (x : a.live u) : b.born u = a.born u := p.birth _ x.home.2

theorem matched : b.matched q y f k ↔ a.matched q y f k := by
  unfold Site.matched; rw [p.film,p.board]

end Prefix

theorem Refines.held_parent (p : Refines a b) (n : a.created b i) (x : b.held q i) :
    a.held q (b.tree.parent i) := by
  obtain ⟨⟨t,h,v⟩,e,f,lt,z,u⟩ := x
  unfold noted at v
  rw [p.board] at v
  have down : ∀ x, regionAt a.board b.tree i x →
      regionAt a.board a.tree (b.tree.parent i) x := by
    simpa only [p.board] using p.inside i n
  exact ⟨⟨_,h,down _ v⟩,e,f,lt,p.inside _ n _ z,p.inside _ n _ u⟩

theorem Graft.delivers (p : Graft a b) (u : ∀ v, E v → a.live v) :
    b.delivers c f k E ↔ a.delivers c f k E :=
  exists_congr fun v => and_congr_right fun h => p.carries (u v h)

end GMP.Search.Wire.Site

