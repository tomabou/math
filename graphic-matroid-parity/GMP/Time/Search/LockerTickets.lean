import GMP.Time.Search.LockerJudge

/-!
# Writing one constant-size registration for the miniature graph
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

abbrev Ticket := (ℕ × ℕ) × (ℕ × Bool × ℕ) × Mini.Sample
abbrev Tickets := Array Ticket
abbrev Request := Print.Request × Bank
abbrev State := Request × Data × Tickets

def request (a : Site) (m : Canopy.Store) (v : Mini.Kit) (r : Vectors.Array2) (i : ℕ) :
    Request := (Print.request a m i,v,r)

def note (a : Site) (i : ℕ) (p : Piece) : Ticket :=
  ((a.site,i),(p.id,p.src,p.time),copy a i p)

def keepNote (y : Tickets) (a : Site) (i : ℕ) (L : List Piece) : Tickets :=
  (y.toList ++ L.map (note a i)).toArray

theorem saveNote : Checked Bit (Cost.appendCell (Y:=Ticket)) := by
  apply Checked.appendCell
  exact .scalar (.pair (.pair .index .index)
    (.pair (.pair .index (.pair .bit .index)) Mini.sample_scalar))

def append (z : State × Piece × Shape × Four) : Run State :=
  let t := z.1.1.1
  let p := z.2.1
  Cost.bind (record (z.1.1,p)) fun l =>
  Cost.bind (Cost.frame Cost.appendCell
    ((z.1.1,z.1.2.1,z.2),z.1.2.2,(t.1.2.2,t.2),(p.1.1,p.2.1,p.1.2.2.2),l)) fun b =>
  Cost.bind (Cost.frame Cost.appendCell
    ((b.1.1,b.1.2.1.2,b.1.2.2.2,b.2),b.1.2.1.1,b.1.2.2.1)) fun u =>
  let v := u.1.1.1
  let f := u.1.2.2.1
  Cost.bind (Cost.frame weigh (((v.1.1.2,v.1.2,v.2),u.1.1.2,u.2,u.1.2.2.2),
    ((v.1.1.1,f.1),f.2),u.1.2.1)) fun w =>
  let j := w.1.1
  ret (((((w.2.1.1.1,j.1),j.2.1),j.2.2),w.1.2.1),(w.1.2.2.1,w.2.2),w.1.2.2.2)

theorem append_checked : Checked Bit append := by
  certify_cost [record_expr,saveNote,savePiece,weigh_checked]

theorem keepNote_nil (y : Tickets) (a : Site) (i : ℕ) :
    keepNote y a i [] = y := by simp [keepNote]

theorem keepNote_append (y : Tickets) (a : Site) (i : ℕ) (L R : List Piece) :
    keepNote y a i (L++R) = keepNote (keepNote y a i L) a i R := by
  simp [keepNote]

theorem keepNote_size (y : Tickets) (a : Site) (i : ℕ) (L : List Piece) :
    (keepNote y a i L).size = y.size+L.length := by simp [keepNote]

end GMP.Search.Wire.Locker

