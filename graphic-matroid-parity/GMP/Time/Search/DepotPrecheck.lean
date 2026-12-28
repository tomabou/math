import GMP.Time.Search.DepotForce

/-!
# Visiting the owner of one of the four marks before insertion
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def release (z : Opened) : Run Active :=
  let a := z.1.1.1
  Cost.bind (Cost.frame Locker.write
    (((a.1.1,a.1.2.1),a.2),z.1.1.2,a.1.2.2,z.2)) fun t =>
  ret ((t.1.1.1,t.1.1.2,t.2),t.1.2)

def check (z : Opened × ℕ) : Run Active :=
  Cost.bind (Cost.size z.1.2.2) fun n =>
  Cost.branch (Cost.lt n z.2) (fun _ => release z.1) (fun _ => force z.1)

abbrev Check := Active × ℕ × ℕ × ℕ × ℕ

def inspect (z : Check) : Run Active :=
  let a := z.1
  let s := a.1.1
  Cost.bind (Cost.frame Fast.owner
    (((s.1,s.2.1),a.1.2,a.2,z.2.1,z.2.2.1,z.2.2.2.1),s.2.2,z.2.2.2.2)) fun w =>
  let t := w.1.2.2
  Cost.bind (Cost.frame pull
    (((w.1.1.1,w.1.1.2,w.2.1),w.1.2.1.1,t.1,w.2.2,t.2),w.2.2,w.1.2.1.2)) fun u =>
  let f := u.1
  let b := f.2.2.2
  check ((((((f.1,f.2.1,u.2.1),f.2.2.1),b.1),b.2.1,b.2.2.2),u.2.2),b.2.2.1)

theorem release_checked : Checked Bit release := by certify_cost [write_checked]
theorem check_checked : Checked Bit check := by certify_cost [release_checked,force_checked]
theorem inspect_checked : Checked Bit inspect := by
  certify_cost [Fast.owner_checked,pull_checked,check_checked]

attribute [local irreducible] pull Locker.write

theorem release_spec (h : Ready g z v r) (l : z.site.tree.leaf i)
    (c : ℕ) (x : Tickets) (y : Batch) :
    release (unpacked z v r x y i g.size c) = (z.state v r x y,7) := by
  simp only [release,unpacked,Rack.state,Rack.vault,Rack.withRows,Cost.bind,
    Cost.frame,write_same (h.storage i l),ret]

theorem inspect_eq (h : Ready g z v r) (c : ℕ) {e : ℕ} (l : GMP.Cluster.Valid g.size e)
    (x : Tickets) (y : Batch) :
    let i := (z.map e).2
    let w := check (unpacked z v r x y i g.size c,g.threshold)
    inspect (z.state v r x y,g.size,g.threshold,c,e) =
      (w.1,(Fast.owner (z.book,e)).2+(9+w.2+1)+1) := by
  have q := (h.index.locate e l).1
  simp only [inspect,Rack.state,Rack.vault,Session.pad,unpacked,Rack.withRows,
    Cost.bind,Cost.frame,(h.owner l).1,pull_spec (h.storage _ q)]

end GMP.Search.Depot

