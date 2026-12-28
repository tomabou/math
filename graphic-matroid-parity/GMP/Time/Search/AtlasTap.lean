import GMP.Time.Search.AtlasSheet

/-!
# Reading a fresh sink from the prepared selectors
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Cliff
attribute [local irreducible] dot signature Geometry.encode climb reveal margin outline wash paint punctured gap
  spot beam slice bisect tag

variable {a : Ink} {f h d : ℕ} {b : Bit}

theorem Segment.outside (w : Segment s p (marks s a) h i d) (l : Tiling s K H p) :
    Outside s a (difference s (block p i d)) := by
  intro e m y
  obtain ⟨j,v,x,_⟩ := (w.covered l).mp y
  exact outside_iff.mpr v.clear _ m x

def tap (s : Store) (p : Tree) (a : Ink) (f : ℕ) (b : Bit) (z : Zone) :=
  if z.1 then ∃ j, p.child z.2.1 j ∧ ¬marked s p (marks s a) j ∧ regionAt s p j f ∧
      value (dot 5 (tag ((s,p.shape j),f)).1 (spot ((s,p.shape j),a)).1) = b
  else emits s p f b z.2.2 z.2.1 (beam ((s,block p z.2.1 z.2.2),a)).1

variable (l : Tiling s K H p) (L : Layout s N K H) (g : Incidence s N)
include l L g

theorem tap_here (n : branch s p (marks s a) i)
    (valid : validInk N a) (r : f ≤ N) (d : ℕ) :
    tap s p a f b (true,i,d) ↔
      (∃ j, Border s p (marks s a) j ∧ regionAt s p j f ∧ p.parent j = i) ∧
      wash s a f = b := by
  simp only [tap,ite_true]
  constructor
  · rintro ⟨j,v,u,x,y⟩
    have z := l.child n.1 v
    have t := (l.proper.family _ _ n.1 z).mpr v
    have e := spot_exact L g (l.bounded z) valid (outside_iff.mpr u)
    exact ⟨⟨j,⟨by rwa [t],z,u⟩,x,t⟩,(e.evaluate r x).symm.trans y⟩
  rintro ⟨⟨j,v,x,y⟩,t⟩
  exact ⟨_,(l.proper.family _ _ n.1 v.node).mp y,v.clear,x,
    ((spot_exact L g (l.bounded v.node) valid (outside_iff.mpr v.clear)).evaluate r x).trans t⟩

theorem tap_iff {z : Zone} (n : Legal s p (marks s a) h z)
    (valid : validInk N a) (r : f ≤ N) :
    tap s p a f b z ↔
      (∃ j, Border s p (marks s a) j ∧ regionAt s p j f ∧ p.parent j ∈ parents p z) ∧
      wash s a f = b := by
  rcases z with ⟨(_|_),i,d⟩
  · change Segment _ _ _ _ _ _ at n
    have q := n.outside l
    have ok := beam_exact L g (l.small n.node n.depth) valid q
    exact (l.emits_iff L g n.node n.depth valid q ok r).trans
      (and_congr (n.covered l) Iff.rfl)
  simpa only [parents,ite_true,List.mem_singleton] using tap_here (b:=b) l L g n valid r d

end GMP.Search.Atlas

