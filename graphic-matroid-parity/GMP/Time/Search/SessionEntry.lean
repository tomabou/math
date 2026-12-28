import GMP.Time.Search.SessionOpen

/-!
# The fresh incoming edge and the owner's identifier
-/

namespace GMP.Search.Wire.Session

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Parcel
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {o : Directory} {c f : ℕ}

abbrev Value := ℕ × TypeId × ℕ
abbrev Line := Emit × Value

def entry (z : Line) : Run (Emit × ℕ) :=
  let r := z.1.1
  Cost.bind (Cost.frame Fast.owner (((r.1,r.2.1),z.1.2,z.2),r.2.2,z.2.2.2)) fun u =>
  let v := u.1.1
  Cost.bind (Print.admit ((((v.1.1,v.2),v.1.2),u.2.2),u.1.2.2,false)) fun l =>
  Cost.bind (Cost.frame publish (((v.1,v.2,u.2.1),u.2.2),l,u.1.2.1)) fun w =>
  ret ((w.1.1,w.2),w.1.2)

theorem entry_checked : Checked Bit entry := by
  certify_cost [Fast.owner_checked,Print.admit_expr,publish_checked]

theorem Bound.entry (g : Bound a N K H o m b) (t : GMP.Cluster.Valid N f)
    (k' : a.col k) (u : a.Current c) (l : Batch) (x : ℕ) :
    ∃ l' d E, Session.entry ((pad a m b,l),x,k,f) = (((pad a m b,l'),(o f).2),d) ∧
      a.Inlets c f k E ∧ Added l l' (Print.source x E) ∧
      d+l'.size ≤ l.size+232+151*VEB.layers N := by
  obtain ⟨w,p⟩ := g.owner t
  obtain ⟨n,r⟩ := g.index.locate f t
  obtain ⟨m',j⟩ := Print.admit_spec (g.given n.1) x k f false
  let e := Print.admit (Print.request a m (o f).2,(x,k,f),false)
  refine ⟨_,(Fast.owner (b,f)).2+(e.2+(4+0+1)+1)+1,_,
    ?_,g.valid.enter k' t.2 n r u,m'.single l,?_⟩
  · simp only [Session.entry,Cost.bind,Cost.frame,pad,w,e,Print.request,publish_eq,ret]
  change e.2 ≤ 132 at j
  change (Fast.owner (b,f)).2+_+1+(l.push e.1).size ≤ _
  rw [Array.size_push]
  omega

end GMP.Search.Wire.Session

