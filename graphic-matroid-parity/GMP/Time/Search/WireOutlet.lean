import GMP.Time.Search.WireSelect

/-!
# Exact direct and block outlet tests
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

attribute [local irreducible] spot readBit combine constCode dot paint beam

def via (a : Site) (q : Ink) (i d : ℕ) := (beam ((a.board,a.band i d),q)).1

variable {q : Ink} {r : Bool} {h : ℕ}

namespace Valid

variable (g : Valid a N K H)
include g

theorem local_iff (n : a.tree.node i) (u : a.row y) (p : validInk N q) (x : f ≤ N) :
    a.delivers c f k (a.directOut q y i r) ↔
      a.here c f i r ∧ ¬a.held q i ∧ a.matched q y f k := by
  constructor
  · rintro ⟨v,⟨t,m,rfl⟩,⟨_,z,_,_,d⟩⟩
    refine ⟨z,picks_iff.mp ⟨_,m⟩,?_⟩
    unfold hit at d
    rw [(g.picked n m p x z.2.1).2] at d
    exact d
  rintro ⟨z,b,d⟩
  obtain ⟨t,m⟩ := picks_iff.mpr b
  obtain ⟨j,e⟩ := g.picked n m p x z.2.1
  refine ⟨_,⟨_,m,rfl⟩,rfl,z,u,j,?_⟩
  unfold hit
  rw [e]
  exact d

theorem via_limit (n : a.tree.node i) (z : a.room i d) (q : Ink) :
    a.via q i d < 1024 :=
  (beam_price g.layout.toLayout g.graphic (g.can_see n z) q).1

theorem span_iff (m : Segment a.board a.tree (marks a.board q) a.height i d)
    (u : a.row y) (p : validInk N q) (x : f ≤ N) :
    a.carries c f k (.span a.site i d y (a.via q i d)) ↔
      difference a.board (a.band i d) f ∧ a.matched q y f k := by
  have z : a.room i d := ⟨m.index,m.depth⟩
  have out := m.outside g.tiling
  have ok := beam_exact g.layout.toLayout g.graphic (g.can_see m.node z) p out
  constructor
  · rintro ⟨_,_,_,_,_,b,e,v⟩
    obtain ⟨r,h⟩ := (g.tiling.emits_iff g.layout.toLayout g.graphic m.node m.depth p out ok x).mp e
    exact ⟨r,by unfold matched; rwa [h]⟩
  rintro ⟨r,h⟩
  refine ⟨rfl,m.node,z,u,g.via_limit m.node z q,wash a.board q f,?_,h⟩
  exact (g.tiling.emits_iff g.layout.toLayout g.graphic m.node m.depth p out ok x).mpr ⟨r,rfl⟩

end Valid

end GMP.Search.Wire.Site

