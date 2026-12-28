import GMP.Time.Search.AtlasPrice

/-!
# Exact second-coordinate masks on clear regions
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
attribute [local irreducible] dot signature Geometry.encode climb reveal margin outline wash paint punctured gap

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

def Outside (s : Store) (a : Ink) (R : Region) :=
  ∀ e, listed (marks s a) e → ¬R e

def Focus (s : Store) (N : ℕ) (r : Shape) (a : Ink) (z : ℕ) :=
  ValidOn s N (region s r) (wash s a) 5 (margin s r).1 z

def Beam (s : Store) (N : ℕ) (u : Chain) (a : Ink) (z : ℕ) :=
  ValidOn s N (difference s u) (wash s a) 10 (outline s u).1 z

variable {a : Ink} {r v : Shape} {u w : Chain} {z : ℕ}

theorem outside_iff :
    Outside s a (regionAt s p i) ↔ ¬marked s p (marks s a) i := by
  constructor
  · rintro h ⟨t,_,q⟩
    exact h _ (item_listed _ _) q
  intro h e mem q
  obtain ⟨t,f,rfl⟩ := list_item mem
  exact h ⟨_,f,q⟩

theorem Focus.evaluate (q : Focus s N r a z) (h : e ≤ N) (m : region s r e) :
    value (dot 5 (tag ((s,r),e)).1 z) = wash s a e := q e h m

variable (L : Layout s N K H) (g : Incidence s N)
include L g

theorem roll_exact (x : Bounded K r) (y : Bounded K v)
    (sub : ∀ e, Valid N e → region s r e → region s v e) (he : e ≤ N) (hit : region s r e) :
    (roll (((s,r),v),(tag ((s,r),e)).1)).1 = (tag ((s,v),e)).1 :=
  climb_spec g (punctured_spec s N r) (x.anchor L) (y.anchor L) sub he hit

theorem spot_exact (x : Bounded K r) (valid : validInk N a) (h : Outside s a (region s r)) :
    Focus s N r a (spot ((s,r),a)).1 :=
  encode_spec g (punctured_spec s N r) (paint_spec s N a) (x.anchor L).1
    (wash_null g a) ((unmarked g valid h).internal g)

theorem beam_exact (x : Small K u) (valid : validInk N a) (h : Outside s a (difference s u)) :
    Beam s N u a (beam ((s,u),a)).1 :=
  encode_spec g (gap_spec s N u) (paint_spec s N a) (outline_cover L x.1 x.2)
    (wash_null g a) ((unmarked g valid h).internal g)

theorem slice_exact (x : Bounded K r) (valid : validInk N a) (h : Outside s a (difference s u))
    (sub : ∀ e ≤ N, region s r e → difference s u e) (ok : Beam s N u a z) :
    Focus s N r a (slice (((s,r),u),z)).1 :=
  ValidOn.narrow ok g (punctured_spec s N r) (x.anchor L).1 (wash_null g a)
    ((unmarked g valid h).internal g) sub

theorem bisect_exact (x : Small K w) (valid : validInk N a) (h : Outside s a (difference s u))
    (sub : ∀ e ≤ N, difference s w e → difference s u e) (ok : Beam s N u a z) :
    Beam s N w a (bisect (((s,w),u),z)).1 :=
  ValidOn.narrow ok g (gap_spec s N w) (outline_cover L x.1 x.2)
    (wash_null g a) ((unmarked g valid h).internal g) sub

end GMP.Search.Atlas

