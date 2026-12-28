import GMP.Time.Search.LockerRoute

/-!
# The exact local registrations and arc of a single insertion
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

attribute [local irreducible] inspect offer give

def port (a : Site) (m : Canopy.Store) (v : Mini.Kit) (r : Vectors.Array2) (i : ℕ)
    (L : List Piece) (x : Tickets) (y : Batch) : Port := ((request a m v r i,data a i L,x),y)

theorem route_spec (g : Ready a N K H n i m v r) (h : Piece.Valid a N p)
    (L : List Piece) (x : Tickets) (y : Batch) (old : Bool) :
    ∃ y' d, route (port a m v r i L x y,p,old) =
      (port a m v r i (L++keep a i [p]) (keepNote x a i (keep a i [p])) y',d) ∧
      Added y y' (added a i p old) ∧
      d+y'.size+(keepNote x a i (keep a i [p])).size ≤ y.size+x.size+17020 := by
  obtain ⟨t,u,c,e,w,z,l⟩ := inspect_spec g.toGiven p
  obtain ⟨d,f,c'⟩ := offer_spec g h L x u w
  obtain ⟨o,r'⟩ := give_spec g.toGiven h z old
  let b := give (((Print.request a m i,p),u),old)
  refine ⟨_,c+(b.2+(4+(d+0+1)+1)+1)+1,?_,o.single y,?_⟩
  · unfold request at f
    simp only [route,port,request,Cost.bind,Cost.frame,e,publish_eq,f,b,ret]
  rw [Array.size_push,keepNote_size]
  have q : (keep a i [p]).length ≤ 1 := List.length_filter_le ..
  change b.2 ≤ 16581 at r'
  omega

theorem dormant (a : Site) (i : ℕ) (p : Piece) (u v : Pin) :
    ¬added a i p false u v := fun h => Bool.false_ne_true h.1

end GMP.Search.Wire.Locker

