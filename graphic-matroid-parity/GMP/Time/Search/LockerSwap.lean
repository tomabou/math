import GMP.Time.Search.LockerBrood

/-!
# Taking one active row and writing it back through an owned array cell
-/

namespace GMP.Search.Wire.Locker

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open Piece
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece}

def vacant : Data := (#[],#[])

def pull (z : ℕ × Rows) : Run (Rows × Data) :=
  Cost.bind (Cost.extend z 0 empty) fun u =>
  Cost.bind (Cost.extend u 0 0) fun w =>
  Cost.exchangeCell (w.1.1.1,w.1.1.2,w.1.2,w.2)

def write (z : ℕ × Rows × Data) : Run Rows :=
  Cost.bind (Cost.exchangeCell z) fun x => ret x.1

theorem pull_checked : Checked Bit pull := by certify_cost [exchange]
theorem write_checked : Checked Bit write := by certify_cost [exchange]

variable {u : Rows} {E : Data}

theorem pull_spec (t : u[i]? = some E) : pull (i,u) = ((u.setIfInBounds i vacant,E),9) := by
  obtain ⟨h,rfl⟩ := getElem?_eq_some_iff.mp t
  simp [pull,Cost.bind,Cost.exchangeCell,Cost.extend,Cost.alloc,vacant,h,Array.setIfInBounds]

theorem write_spec (t : i < u.size) (D : Data) :
    write (i,u.setIfInBounds i vacant,D) = (u.setIfInBounds i D,6) := by
  simp [write,Cost.bind,Cost.exchangeCell,ret,Array.setIfInBounds,t]

theorem write_same (t : u[i]? = some E) :
    write (i,u.setIfInBounds i vacant,E) = (u,6) := by
  obtain ⟨h,rfl⟩ := getElem?_eq_some_iff.mp t
  rw [write_spec h]
  simp [Array.setIfInBounds,h]

abbrev Change := (Cabinet × Logs) × ℕ × Piece

def fillOne (z : (Cabinet × Logs) × ℕ × Piece) : Run (Cabinet × Logs) :=
  let u := z.1.1
  let t := z.1.2
  Cost.bind (Cost.frame pull ((u.1,t,z.2),z.2.1,u.2)) fun v =>
  let g := v.1.1
  let l := v.1.2.1
  Cost.bind (Cost.frame route (v.2.1,((((g.1,v.1.2.2.1),g.2),v.2.2,l.1),l.2),v.1.2.2.2,false)) fun w =>
  let b := w.2.1
  Cost.bind (Cost.frame write (((b.1.1.1,b.1.2),b.2.2,w.2.2),b.1.1.2,w.1,b.2.1)) fun t =>
  ret ((t.1.1,t.2),t.1.2)

theorem fillOne_checked : Checked Bit fillOne := by
  certify_cost [pull_checked,route_checked,write_checked]

end GMP.Search.Wire.Locker

