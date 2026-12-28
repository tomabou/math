import GMP.Time.Search.AtlasOracle

/-!
# Decoding segments into their marked branch vertices
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Cliff

def parents (p : Tree) (z : Zone) : List ℕ :=
  if z.1 then [z.2.1] else (List.range' 1 (2^z.2.2)).map (p.up z.2.1)

def branch (s : Store) (p : Tree) (a : Four) (i : ℕ) :=
  p.node i ∧ 0 < p.base i ∧ marked s p a i

structure Segment (s : Store) (p : Tree) (a : Four) (h i d : ℕ) : Prop where
  node : p.node i
  index : d < h
  depth : 2^d < p.depth i
  active : marked s p a i
  same : flags s p a i = flags s p a (p.path i d)

def Legal (s : Store) (p : Tree) (a : Four) (h : ℕ) (z : Zone) :=
  if z.1 then branch s p a z.2.1 else Segment s p a h z.2.1 z.2.2

variable {a : Four} {t h : ℕ}

namespace Track

variable (w : Track s K H p a t i h)
include w

theorem expands : w.strip.Expands (parents p) := by
  constructor
  · intro j d _ _
    change (List.range' 1 (2^d)).map (p.up (p.up i j)) =
      (List.range' (j+1) (2^d)).map (p.up i)
    apply List.ext_getElem (by simp)
    intro k u v
    simp only [List.getElem_map,List.getElem_range',← Canopy.Tree.up_add,Nat.add_assoc]
  intro j _
  rfl

theorem span {j d : ℕ} (n : d < h) (z : w.strip.moves j d) :
    Segment s p a h (p.up i j) d := by
  have g : j+2^d < p.depth i := z.1
  have r := (Nat.le_add_right j (2^d)).trans_lt g
  have u := w.tile.proper.ancestor w.leaf.1.2 r
  have v := w.tile.proper.ancestor w.leaf.1.2 g
  refine ⟨u,n,?_,w.active r,?_⟩
  · rw [w.tile.proper.distance w.leaf.1.2]
    omega
  rw [Canopy.Tree.path,← Canopy.Tree.up_add]
  exact (score_le a u v (fun _ => w.tile.in_chain w.leaf.1 g (Nat.le_add_right ..))).2 z.2

theorem validZone {z : Zone} (u : w.strip.validZone z) : Legal s p a h z := by
  rcases u with ⟨j,d,q,n,_,rfl⟩|⟨j,q,_,_,rfl⟩
  · exact w.span q n
  exact ⟨w.tile.proper.ancestor w.leaf.1.2 q,w.tile.proper_branch w.leaf.1 q,w.active q⟩

end Track

end GMP.Search.Atlas

