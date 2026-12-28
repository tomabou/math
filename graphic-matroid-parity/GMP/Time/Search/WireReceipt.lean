import GMP.Time.Search.WireBeam

/-!
# The orientation of every new outlet and exact assignment at birth
-/

namespace GMP.Search.Wire.Site

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j e d f c z t : ℕ} {k : TypeId} {y : Pattern}

open Cliff

def covers (a : Site) (q : Ink) (zs : List Zone) :=
  Report a.board a.tree (marks a.board q) a.height (· < 4) zs

variable {q : Ink} {v : Pin} {zs : List Zone}

namespace Valid

variable (g : Valid a N K H)
include g

theorem fresh_live (m : a.covers q zs) (x : a.freshOut q y zs v) :
    a.live v ∧ left v = false := by
  rcases x with ⟨z,r,l⟩|⟨i,n,_,t,_,rfl⟩
  · exact g.loaded (m.valid _ r) l
  exact ⟨⟨rfl,n.1⟩,rfl⟩

theorem beams_iff (m : a.covers q zs) (u : a.row y) (p : validInk N q)
    (r : GMP.Cluster.Valid N f) (n : a.tree.leaf i) (h : regionAt a.board a.tree i f) :
    a.delivers c f k (a.beams q y zs) ↔ ¬a.markedAt q i ∧ a.matched q y f k := by
  constructor
  · rintro ⟨v,⟨z,t,x⟩,l⟩
    obtain ⟨⟨j,b,y,_⟩,d⟩ := (g.open_iff (m.valid z t) u p r.2).mp ⟨v,x,l⟩
    obtain ⟨s,e,rfl⟩ := g.tiling.owner_path n b.node h y
    exact ⟨fun q => b.clear (g.tiling.up_mark n.1 e q),d⟩
  rintro ⟨out,d⟩
  have root : marked a.board a.tree (marks a.board q) 1 :=
    ⟨0,by decide,g.tiling.whole g.layout
      (mark_valid g.graphic p (item_listed _ 0))⟩
  obtain ⟨j,b,l⟩ := g.tiling.ascend root n.1 out h
  have loaded := (m.exact _).mpr ⟨b.active,(leader_eq b.active.1 b.active.2.2).1⟩
  obtain ⟨z,t,v⟩ := List.mem_flatMap.mp loaded
  obtain ⟨x,w,e⟩ := (g.open_iff (c:=c) (m.valid _ t) u p r.2).mpr ⟨⟨_,b,l,v⟩,d⟩
  exact ⟨_,⟨_,t,w⟩,e⟩

theorem points_iff (u : a.row y) (p : validInk N q) (r : f ≤ N)
    (n : a.tree.leaf i) (h : regionAt a.board a.tree i f) :
    a.delivers c f k (a.points q y) ↔
      a.markedAt q i ∧ ¬a.held q i ∧ a.matched q y f k := by
  constructor
  · rintro ⟨v,⟨j,b,x,l⟩,z⟩
    obtain ⟨d,side⟩ := (g.local_iff b.1 u p r).mp ⟨v,l,z⟩
    obtain ⟨t,s,e⟩ := g.tiling.owner_path n b.1 h d.2.1
    cases t with
    | zero => change i = j at e; subst j; exact (And.intro x side)
    | succ t =>
      have q := g.tiling.proper_branch n.1 s
      rw [e,b.2] at q
      omega
  rintro ⟨v,d⟩
  obtain ⟨z,x,l⟩ := (g.local_iff (c:=c) (r:=true) n.1 u p r).mpr
    ⟨⟨n.1,h,.inl rfl⟩,d⟩
  exact ⟨z,⟨_,n,v,x⟩,l⟩

end Valid

end GMP.Search.Wire.Site

