import GMP.Time.Search.LockerMany

/-!
# Allocating a child row and populating it from the parent's records
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

abbrev Rows := Array Data
abbrev Cabinet := (Print.Source × Bank) × Rows
abbrev Logs := Tickets × Batch
abbrev Work := Cabinet × Array Piece × Logs

theorem cell : GMP.Cost.Cell Bit Data :=
  .pair (.ref (.scalar piece_scalar)) (.ref (.scalar .index))

theorem saveData : Checked Bit (Cost.appendCell (Y:=Data)) := .appendCell cell
theorem exchange : Checked Bit (Cost.exchangeCell (Y:=Data)) := .exchangeCell cell

def cabinet (a : Site) (m : Canopy.Store) (v : Mini.Kit) (r : Vectors.Array2) (u : Rows) :
    Cabinet := ((((a.board,m),a.film),v,r),u)

def work (a : Site) (m : Canopy.Store) (v : Mini.Kit) (r : Vectors.Array2) (u : Rows)
    (L : List Piece) (x : Tickets) (y : Batch) : Work := (cabinet a m v r u,L.toArray,x,y)

def spawn (z : ℕ × Work) : Run Work :=
  Cost.bind (Cost.extend z 0 empty) fun a =>
  Cost.bind (Cost.extend a 0 0) fun b =>
  let w := b.1.1.2
  let t := w.1.1
  Cost.bind (Cost.frame scan (w.1.2,w.2.1,((((t.1,b.1.1.1),t.2),(b.1.2,b.2),w.2.2.1),w.2.2.2))) fun s =>
  let q := s.2.2.1
  Cost.bind (Cost.frame Cost.appendCell
    (((q.1.1.1,q.1.2),s.2.1,q.2.2,s.2.2.2),s.1,q.2.1)) fun u =>
  ret ((u.1.1,u.2),u.1.2)

theorem spawn_checked : Checked Bit spawn := by certify_cost [scan_checked,saveData]

variable (g : Ready a N K H n i m v r)
include g
attribute [local irreducible] scan

theorem spawn_spec (h : ∀ p ∈ L, Piece.Valid a N p)
    (u : Rows) (x : Tickets) (y : Batch) :
    ∃ y' d, spawn (i,work a m v r u L x y) =
      (work a m v r (u.push (data a i (keep a i L))) L (keepNote x a i (keep a i L)) y',d) ∧
      Added y y' (copies a i L) ∧
      d+y'.size+(keepNote x a i (keep a i L)).size ≤ y.size+x.size+14+17024*L.length := by
  obtain ⟨z,d,t,q,l⟩ := scan_spec g h x y
  refine ⟨z,1+(1+(d+(4+0+1)+1)+1)+1,?_,q,by omega⟩
  simp only [port,request,Print.request,data,labels,List.flatMap_nil] at t
  simp only [spawn,work,cabinet,Cost.bind,Cost.frame,Cost.extend,Cost.alloc,Array.replicate_zero,
    Cost.appendCell,t,ret]
  rfl

end GMP.Search.Wire.Locker

