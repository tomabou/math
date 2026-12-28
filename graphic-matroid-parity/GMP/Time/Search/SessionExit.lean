import GMP.Time.Search.SessionEntry

/-!
# Attaching the outgoing edges and finding all affected owners
-/

namespace GMP.Search.Wire.Session

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Parcel
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {o : Directory} {c f : ℕ}

abbrev Path := ℕ × Pattern × Ink
abbrev Letter := Emit × Path

def exit (z : Letter) : Run (Emit × Four) :=
  let r := z.1.1
  Cost.bind (marksRead (r.1.1,z.2.2.2)) fun f =>
  Cost.bind (Cost.frame Fast.owners
    (((r.1,r.2.1),z.1.2,z.2.1,z.2.2.1,z.2.2.2,f),r.2.2,f)) fun u =>
  let v := u.1.1
  Cost.bind (Cost.frame Print.connect
    (u.2,((((v.1.1,v.2),v.1.2),u.1.2.2),u.2.2),u.1.2.1)) fun w =>
  let q := w.2.1.1
  ret ((((q.1.1,q.2),q.1.2,w.1.1),w.2.2),w.1.2)

theorem exit_checked : Checked Bit exit := by
  certify_cost [Fast.owners_checked,marksRead_checked,Print.connect_checked]

theorem Bound.exit (g : Bound a N K H o m b) (p : validInk N q)
    (r : a.row y) (u : a.Current c) (l : Batch) (x : ℕ) :
    ∃ l' d E, Session.exit ((pad a m b,l),x,y,q) =
        (((pad a m b,l'),Fast.names o (marks a.board q)),d) ∧
      a.Outlets N c q y E ∧ Added l l' (Print.sink x E) ∧
      d+l'.size ≤ l.size+1400387+1400000*a.height+604*VEB.layers N := by
  obtain ⟨eq,cost,h⟩ := g.owners p
  obtain ⟨l',d,s,j,v,w,price⟩ := Print.connect_spec g.toSet h x y p l
  refine ⟨l',12+((Fast.owners (b,marks a.board q)).2+(d+0+1)+1)+1,_,
    ?_,g.valid.receipt g.index v r p u,w,by omega⟩
  unfold Print.env Print.letter at j
  simp only [Session.exit,Cost.bind,Cost.frame,pad,marksRead_eq,eq,j,ret]

end GMP.Search.Wire.Session

