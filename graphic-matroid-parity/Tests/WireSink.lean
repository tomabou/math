import Tests.WireBirth
import Tests.FreshOutlet

/-!
# Only one reachable relay can feed a given sink

The unmarked child is selected once. Later splits may add arcs to
the same sink for other branches, or for sources that arrive later.
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
open Atlas

attribute [local irreducible] roll slice bisect tag spot readBit combine beam paint
variable {a b : Site} {K N H i j e d f c z t τ : ℕ} {k : TypeId} {y : Pattern}
  {u v w : Pin} {q : Ink} {E F : Pin → Prop}

namespace Simple

structure Sink (a : Site) (N τ : ℕ) (q : Ink) (y : Pattern) (E : Pin → Prop) : Prop
    extends a.Outlets N τ q y E where
  clear : ∀ ⦃c f k i⦄, GMP.Cluster.Valid N f → a.tree.leaf i →
    regionAt a.board a.tree i f → a.delivers c f k E → ¬a.held q i
  unique : ∀ ⦃c f k i v w⦄, GMP.Cluster.Valid N f → a.tree.leaf i →
    regionAt a.board a.tree i f →
    (E v ∧ a.carries c f k v) → (E w ∧ a.carries c f k w) → v = w

theorem receipt {o : Parcel.Directory} {zs : List Cliff.Zone}
    (g : a.Valid N K H) (idx : Indexed a.board N a.tree o)
    (m : a.covers q zs) (u : a.row y) (p : validInk N q) (age : a.Current τ) :
    Sink a N τ q y (a.freshOut q y zs) := by
  refine ⟨g.receipt idx m u p age,?_,?_⟩
  · exact fun _ _ _ _ r n x d => ((g.fresh_iff m u p r n x).mp d).1
  exact fun _ _ _ _ _ _ r n x => g.fresh_unique m u p r n x

namespace Sink

variable (s : Sink a N τ q y E) (p : a.Refines b)
include s p

theorem earlier (r : GMP.Cluster.Valid N f) (n : b.tree.leaf i)
    (x : regionAt b.board b.tree i f) (d : b.delivers c f k E) :
    ¬b.held q i ∧ (a.created b i → ¬a.held q (b.tree.parent i)) := by
  have h := (p.toGraft.delivers s.active).mp d
  by_cases old : a.tree.node i
  · have x' := (p.region old.2 ▸ x : regionAt a.board a.tree i f)
    exact ⟨fun t => s.clear r (p.fixed i n old) x' h ((p.held old).mp t),
      fun t => (t.2 old).elim⟩
  have new : a.created b i := ⟨n.1,old⟩
  have t := s.clear r (p.parent_leaf i new) (p.inside i new _ x) h
  exact ⟨fun z => t (p.held_parent new z),fun _ => t⟩

theorem same (r : GMP.Cluster.Valid N f) (n : b.tree.leaf i)
    (x : regionAt b.board b.tree i f)
    (d : E v ∧ b.carries c f k v) (d' : E w ∧ b.carries c f k w) : v = w := by
  have h := s.unique (i:=i) (c:=c) (k:=k) (v:=v) (w:=w) r
  have t := (p.toGraft.carries (s.active v d.1)).mp d.2
  have t' := (p.toGraft.carries (s.active w d'.1)).mp d'.2
  by_cases old : a.tree.node i
  · have x' := (p.region old.2 ▸ x : regionAt a.board a.tree i f)
    exact h (p.fixed i n old) x' ⟨d.1,t⟩ ⟨d'.1,t'⟩
  have new : a.created b i := ⟨n.1,old⟩
  exact s.unique r (p.parent_leaf i new) (p.inside i new _ x) ⟨d.1,t⟩ ⟨d'.1,t'⟩

theorem fork (g : b.Valid N K H) (t : a.Fresh b τ)
    (e : ∀ v, F v ↔ E v ∨ a.inheritedOut b q y v) : Sink b N τ q y F := by
  refine ⟨s.toOutlets.fork p g t e,?_,?_⟩
  · intro c f k i r n x d
    rcases (delivers_union F e).mp d with a|a
    · exact (s.earlier p r n x a).1
    have row : b.row y := by rw [p.row]; exact s.row
    exact ((AtBirth.admitted_iff p g row s.ink r.2 n x).mp a).2.2.2.1
  intro c f k i v w r n x d d'
  have off : b.delivers c f k E → b.delivers c f k (a.inheritedOut b q y) → False := by
    rintro old ⟨_,u,h⟩
    obtain ⟨u',y',_⟩ := AtBirth.locate p g n x u h
    exact (s.earlier p r n x old).2 u' y'
  rcases (e v).mp d.1 with u|u <;> rcases (e w).mp d'.1 with u'|u'
  · exact s.same p r n x ⟨u,d.2⟩ ⟨u',d'.2⟩
  · exact (off ⟨_,u,d.2⟩ ⟨_,u',d'.2⟩).elim
  · exact (off ⟨_,u',d'.2⟩ ⟨_,u,d.2⟩).elim
  exact (AtBirth.locate p g n x u d.2).2.2.2.unique (AtBirth.locate p g n x u' d'.2).2.2.2

end Sink
end Simple

end GMP.Search.Wire.Site
