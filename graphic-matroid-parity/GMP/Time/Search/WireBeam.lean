import GMP.Time.Search.WireOutlet

/-!
# Exact coverage by one compressed gate lookup
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

open Cliff
attribute [local irreducible] spot readBit beam

def openOut (a : Site) (q : Ink) (y : Pattern) (z : Zone) (v : Pin) :=
  if z.1 then ∃ j, a.tree.child z.2.1 j ∧ ¬a.markedAt q j ∧ a.directOut q y j true v
  else v = .span a.site z.2.1 z.2.2 y (a.via q z.2.1 z.2.2)

def beams (a : Site) (q : Ink) (y : Pattern) (zs : List Zone) (v : Pin) :=
  ∃ z ∈ zs, a.openOut q y z v

def points (a : Site) (q : Ink) (y : Pattern) (v : Pin) :=
  ∃ i, a.tree.leaf i ∧ a.markedAt q i ∧ a.directOut q y i true v

def freshOut (a : Site) (q : Ink) (y : Pattern) (zs : List Zone) (v : Pin) :=
  a.beams q y zs v ∨ a.points q y v

def readsZone (a : Site) (q : Ink) (z : Zone) :=
  Legal a.board a.tree (marks a.board q) a.height z

variable {q : Ink} {z : Zone} {v : Pin}

namespace Valid

variable (g : Valid a N K H)
include g

theorem loaded (m : a.readsZone q z) (u : a.openOut q y z v) :
    a.live v ∧ left v = false := by
  rcases z with ⟨(_|_),i,d⟩
  · change Segment _ _ _ _ _ _ at m
    change v = .span .. at u
    subst v
    exact ⟨⟨rfl,m.node,m.index,m.depth⟩,rfl⟩
  change Atlas.branch _ _ _ _ at m
  obtain ⟨j,n,_,t,_,rfl⟩ := u
  exact ⟨⟨rfl,g.tiling.child m.1 n⟩,rfl⟩

theorem open_iff (m : a.readsZone q z) (u : a.row y) (p : validInk N q) (r : f ≤ N) :
    a.delivers c f k (a.openOut q y z) ↔
      (∃ j, Atlas.Border a.board a.tree (marks a.board q) j ∧
        regionAt a.board a.tree j f ∧ a.tree.parent j ∈ parents a.tree z) ∧
        a.matched q y f k := by
  rcases z with ⟨(_|_),i,d⟩
  · change Segment _ _ _ _ _ _ at m
    simp only [delivers,openOut,Bool.false_eq_true,ite_false,exists_eq_left]
    exact (g.span_iff m u p r).trans (and_congr (m.covered g.tiling) Iff.rfl)
  change Atlas.branch _ _ _ _ at m
  simp only [delivers,openOut,ite_true,parents,List.mem_singleton]
  constructor
  · rintro ⟨v,⟨j,n,x,l⟩,h⟩
    have e := g.tiling.child m.1 n
    obtain ⟨z,_,t⟩ := (g.local_iff e u p r).mp ⟨_,l,h⟩
    have d := (g.tiling.proper.family _ _ m.1 e).mpr n
    exact ⟨⟨j,⟨by rwa [d],e,x⟩,z.2.1,d⟩,t⟩
  rintro ⟨⟨j,n,x,h⟩,t⟩
  have d := (g.tiling.proper.family _ _ m.1 n.node).mp h
  obtain ⟨v,l,e⟩ := (g.local_iff (c:=c) (r:=true) n.node u p r).mpr
    ⟨⟨n.node,x,.inl rfl⟩,fun z => n.clear z.1,t⟩
  exact ⟨_,⟨_,d,n.clear,l⟩,e⟩

end Valid

end GMP.Search.Wire.Site

