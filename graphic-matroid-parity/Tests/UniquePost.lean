import Tests.WireRoutes
import GMP.Time.Search.DepotAdmit

/-!
# Registration certifies unique routes at the original cost

The two branches use the same emitted edges and owner lookups as the
ordinary posting lemma. We retain the first-inlet and single-outlet
properties of these edges for later splits.
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Piece Wire.Locker Atlas

attribute [local irreducible] roll slice bisect tag

variable {a : Site} {N K H c f : ℕ} {k : TypeId} {q : Ink} {y : Pattern}
  {m : Canopy.Store} {b : VEB.Index} {o : Parcel.Directory}
  {g : Rates} {z : Rack} {v : Mini.Kit} {r : Vectors.Array2} {p : Piece} {E : Pin → Prop}

def SimplePost (a : Site) (N : ℕ) (p : Piece) (E : Pin → Prop) :=
  if p.src then Site.Simple.Source a p.time p.rank p.col E
  else Site.Simple.Sink a N p.time p.path p.row E

theorem SimplePost.joined (h : SimplePost a N p E) : Joined a N p E := by
  unfold SimplePost at h
  unfold Joined
  split at h <;> rename_i e
  · rw [ite_eq_left e]
    exact h.toInlets
  · rw [ite_eq_right e]
    exact h.toOutlets

section

open Wire.Session

private theorem entry_unique (g : Bound a N K H o m b) (t : GMP.Cluster.Valid N f)
    (k' : a.col k) (u : a.Current c) (l : Batch) (x : ℕ) :
    ∃ l' d E, Session.entry ((pad a m b,l),x,k,f) = (((pad a m b,l'),(o f).2),d) ∧
      Site.Simple.Source a c f k E ∧ Added l l' (Print.source x E) ∧
      d+l'.size ≤ l.size+232+151*VEB.layers N := by
  obtain ⟨w,p⟩ := g.owner t
  obtain ⟨n,r⟩ := g.index.locate f t
  obtain ⟨m',j⟩ := Print.admit_spec (g.given n.1) x k f false
  let e := Print.admit (Print.request a m (o f).2,(x,k,f),false)
  refine ⟨_,(Fast.owner (b,f)).2+(e.2+(4+0+1)+1)+1,_,
    ?_,Site.Simple.enter g.valid k' t.2 n r u,m'.single l,?_⟩
  · simp only [Session.entry,Cost.bind,Cost.frame,pad,w,e,Print.request,publish_eq,ret]
  change e.2 ≤ 132 at j
  change (Fast.owner (b,f)).2+_+1+(l.push e.1).size ≤ _
  rw [Array.size_push]
  omega

private theorem exit_unique (g : Bound a N K H o m b) (p : validInk N q)
    (r : a.row y) (u : a.Current c) (l : Batch) (x : ℕ) :
    ∃ l' d E, Session.exit ((pad a m b,l),x,y,q) =
        (((pad a m b,l'),Fast.names o (marks a.board q)),d) ∧
      Site.Simple.Sink a N c q y E ∧ Added l l' (Print.sink x E) ∧
      d+l'.size ≤ l.size+1400387+1400000*a.height+604*VEB.layers N := by
  obtain ⟨eq,cost,h⟩ := g.owners p
  obtain ⟨l',d,s,j,v,w,price⟩ := Print.connect_spec g.toSet h x y p l
  refine ⟨l',12+((Fast.owners (b,marks a.board q)).2+(d+0+1)+1)+1,_,
    ?_,Site.Simple.receipt g.valid g.index v r p u,w,by omega⟩
  unfold Print.env Print.letter at j
  simp only [Session.exit,Cost.bind,Cost.frame,pad,marksRead_eq,eq,j,ret]

end

attribute [local irreducible] Session.entry Session.exit

theorem post_unique (h : Ready g z v r) (q : Piece.Valid z.site g.size p)
    (w : z.site.Current p.time) (x : Tickets) (y : Batch) :
    ∃ l d E, post (z.state v r x y,p) = ((z.state v r x l,ownerSet z p),d) ∧
      SimplePost z.site g.size p E ∧ Added y l (posting p E) ∧
      d+l.size ≤ y.size+toll g z.site := by
  cases b : p.src with
  | true =>
    obtain ⟨l,d,E,e,i,a,c⟩ := entry_unique h.toBound q.rank q.col w y p.id
    refine ⟨l,0+(d+0+1)+1,E,?_,by simpa [SimplePost,b] using i,by simpa [posting,b] using a,
      by unfold toll; omega⟩
    simp only [post,Cost.branch,Cost.bind,Cost.frame,Rack.state,Rack.vault,ownerSet,ret,
      ← show p.src = p.2.1 from rfl,b,ite_true]
    simp only [Piece.id,Piece.col,Piece.rank] at e
    simp only [e,Piece.tokens,b,ite_true]
    rfl
  | false =>
    obtain ⟨l,d,E,e,i,a,c⟩ := exit_unique h.toBound q.ink q.site w y p.id
    refine ⟨l,0+(d+0+1)+1,E,?_,by simpa [SimplePost,b] using i,by simpa [posting,b] using a,
      by unfold toll; omega⟩
    simp only [Piece.id,Piece.row,Piece.path] at e
    simp only [post,Cost.branch,Cost.bind,Cost.frame,Rack.state,Rack.vault,ownerSet,ret,
      ← show p.src = p.2.1 from rfl,b,Bool.false_eq_true,ite_false]
    simp only [e,Piece.tokens,b,Bool.false_eq_true,ite_false]
    rfl

end GMP.Search.Depot
