import GMP.Time.Search.WireAges

/-!
# Sink assignment remains complete through every split
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

variable {b : Site} {q : Ink} {E F : Pin → Prop} {τ : ℕ}

theorem Outlets.fork (l : a.Outlets N τ q y E) (p : a.Refines b) (g : b.Valid N K H)
    (t : a.Fresh b τ) (e : ∀ v, F v ↔ E v ∨ a.inheritedOut b q y v) :
    b.Outlets N τ q y F := by
  have u : b.row y := by rw [p.row]; exact l.row
  refine ⟨u,l.ink,?_,?_,?_,?_⟩
  · intro v x
    exact ((e v).mp x).elim (fun h => p.live (l.active _ h)) (fun h => (h.live t).1)
  · intro v x
    rcases (e v).mp x with h|h
    · rw [p.born (l.active _ h)]
      exact l.age _ h
    have r := (h.live t).2
    exact iff_of_false (by rw [r.1]; decide) (not_le.mpr r.2)
  · intro c f k r x
    rw [delivers_union _ e,p.toGraft.delivers l.active] at x
    rcases x with h|⟨v,⟨i,n,_,z⟩,w⟩
    · exact p.matched.mpr (l.sound r h)
    exact ((g.local_iff n.1 u l.ink r.2).mp ⟨v,z,w⟩).2.2
  intro c f k i r now n x
  rw [delivers_union _ e,p.toGraft.delivers l.active,
    previous p g u l.ink r.2 now n x,p.matched]
  by_cases old : a.tree.node i
  · have w := (p.region old.2 ▸ x : regionAt a.board a.tree i f)
    rw [l.full r (p.current now) (p.fixed i n old) w,p.held old]
    exact or_iff_left fun b => b.1.2 old
  have v : a.created b i := ⟨n.1,old⟩
  rw [l.full r (p.current now) (p.parent_leaf i v) (p.inside i v f x)]
  constructor
  · rintro (⟨m,h⟩|⟨_,_,w⟩)
    · exact ⟨fun y => m (p.held_parent v y),h⟩
    exact w
  intro w
  by_cases m : a.held q (b.tree.parent i)
  · exact .inr ⟨v,m,w⟩
  exact .inl ⟨m,w.2⟩

theorem Valid.expand {w : Canopy.Plan} {M : Multiset ℕ}
    (g : Valid a N K H) (m : a.tree.leaf i) (z : Parcel.Balanced a.board K H (a.tree.shape i) M w.1)
    (t : a.Current w.2.1) : Valid (a.expand i w) N K H := by
  refine ⟨g.layout,g.graphic,g.tiling.split m z,g.bound,?_⟩
  have p := refinement g.tiling m z
  intro j n u
  by_cases old : a.tree.node j
  · rw [p.parent _ old.2] at u
    rw [p.parent _ old.2,p.birth _ (g.tiling.proper.closed _ old.2),p.birth _ old.2]
    exact g.age j old u
  have v : a.created (a.expand i w) j := ⟨n,old⟩
  have y := (p.parent_leaf _ v).1
  rw [p.birth _ y.2,created_birth m.1 v]
  exact t _ y

end GMP.Search.Wire.Site

