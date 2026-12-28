import Tests.WireSource
import Tests.WireSink
import GMP.Time.Search.DepotRecent

/-!
# Uniqueness of a directed route through one site

A path is its list of relays, in reverse order.  We count paths
in the simple graph, not copies of the same arc in an event list.
The source and sink can enter in either order.
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
open Atlas

attribute [local irreducible] roll slice bisect tag spot readBit combine beam paint
variable {a b : Site} {K N H i j e d f c z t τ : ℕ} {k : TypeId} {y : Pattern}
  {u v w : Pin} {q : Ink} {E F : Pin → Prop}

namespace Simple

def Via (a : Site) (E F : Pin → Prop) (xs : List Pin) :=
  ∃ v, F v ∧ Route a E v xs

theorem via_unique (g : a.Valid N K H) (s : Source a c f k E)
    (l : Sink a N τ q y F) (r : GMP.Cluster.Valid N f)
    (n : a.tree.leaf i) (h : regionAt a.board a.tree i f)
    {xs ys : List Pin} (x : Via a E F xs) (z : Via a E F ys) : xs = ys := by
  obtain ⟨v,p,d⟩ := x
  obtain ⟨w,t,e⟩ := z
  have eq := l.unique r n h ⟨p,d.live g s.toInlets r.2⟩ ⟨t,e.live g s.toInlets r.2⟩
  subst w
  exact Route.unique g s r.2 d e

/-- This applies after any number of splits. A source which was
already present at the time of a split cannot take a new left outlet. -/
theorem exact_route (g : a.Valid N K H) (s : Source a c f k E)
    (l : Sink a N τ q y F) (r : GMP.Cluster.Valid N f)
    (n : a.tree.leaf i) (h : regionAt a.board a.tree i f) :
    (∃! xs, Via a E F xs) ↔ a.delivers c f k F := by
  constructor
  · rintro ⟨_,⟨_,o,d⟩,_⟩
    exact ⟨_,o,d.live g s.toInlets r.2⟩
  rintro ⟨v,o,d⟩
  obtain ⟨xs,path⟩ := (Route.exists_iff g s.toInlets r.2).mpr d
  have out : Via a E F xs := ⟨v,o,path⟩
  exact ⟨xs,out,fun _ y => via_unique g s l r n h y out⟩

/-- Just after the later registration, the matching test and the
decision between the directed graph and the small graph are exact. -/
theorem at_registration (g : a.Valid N K H) (s : Source a c f k E)
    (l : Sink a N τ q y F) (r : GMP.Cluster.Valid N f)
    (n : a.tree.leaf i) (h : regionAt a.board a.tree i f)
    (age : a.Current c ∨ a.Current τ) :
    (∃! xs, Via a E F xs) ↔ ¬a.held q i ∧ a.matched q y f k := by
  rw [exact_route g s l r n h]
  rcases age with u|u
  · exact l.full r u n h
  refine ⟨fun d => ⟨l.clear r n h d,l.sound r d⟩,?_⟩
  intro z
  obtain ⟨v,o,d⟩ := (l.full r u n h).mpr z
  have t := (l.age _ o).mpr (u _ (l.active _ o).home)
  exact ⟨v,o,Depot.forward_carries t d⟩

end Simple

end GMP.Search.Wire.Site
