import GMP.Time.Search.DepotPacked

/-!
# Connecting either sort of terminal to the permanent directed structure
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def Joined (a : Site) (N : ℕ) (p : Piece) (E : Pin → Prop) :=
  if p.src then a.Inlets p.time p.rank p.col E else a.Outlets N p.time p.path p.row E

def posting (p : Piece) (E : Pin → Prop) :=
  if p.src then Print.source p.id E else Print.sink p.id E

def post (z : Active × Piece) : Run (Active × Four) :=
  let a := z.1
  let p := z.2
  let t := ((a.1.1,a.2.2),p.1.1)
  Cost.branch (ret p.2.1)
    (fun _ => Cost.bind (Cost.frame Session.entry
      ((a.1.2,a.2.1),t.1,t.2,p.2.2.1.1,p.2.2.1.2)) fun u =>
      let f := u.2.2
      ret (((u.2.1.1,u.1.1),u.1.2,u.2.1.2),f,f,f,f))
    (fun _ => Cost.bind (Cost.frame Session.exit
      ((a.1.2,a.2.1),t.1,t.2,p.2.2.2.1,p.2.2.2.2)) fun u =>
      ret (((u.2.1.1,u.1.1),u.1.2,u.2.1.2),u.2.2))

theorem post_checked : Checked Bit post := by
  certify_cost [Session.entry_checked,Session.exit_checked]

def ownerSet (z : Rack) (p : Piece) := Fast.names z.map (p.tokens z.site.board)

def toll (g : Rates) (a : Site) := 1400389+1400000*a.height+604*VEB.layers g.size

attribute [local irreducible] Session.entry Session.exit

theorem post_spec (h : Ready g z v r) (q : Piece.Valid z.site g.size p)
    (w : z.site.Current p.time) (x : Tickets) (y : Batch) :
    ∃ l d E, post (z.state v r x y,p) = ((z.state v r x l,ownerSet z p),d) ∧
      Joined z.site g.size p E ∧ Added y l (posting p E) ∧
      d+l.size ≤ y.size+toll g z.site := by
  cases b : p.src with
  | true =>
    obtain ⟨l,d,E,e,i,a,c⟩ := h.entry q.rank q.col w y p.id
    refine ⟨l,0+(d+0+1)+1,E,?_,by simpa [Joined,b] using i,by simpa [posting,b] using a,by unfold toll; omega⟩
    simp only [post,Cost.branch,Cost.bind,Cost.frame,Rack.state,Rack.vault,ownerSet,ret,
      ← show p.src = p.2.1 from rfl,b,ite_true]
    simp only [Piece.id,Piece.col,Piece.rank] at e
    simp only [e,Piece.tokens,b,ite_true]
    rfl
  | false =>
    obtain ⟨l,d,E,e,i,a,c⟩ := h.exit q.ink q.site w y p.id
    refine ⟨l,0+(d+0+1)+1,E,?_,by simpa [Joined,b] using i,by simpa [posting,b] using a,
      by unfold toll; omega⟩
    simp only [Piece.id,Piece.row,Piece.path] at e
    simp only [post,Cost.branch,Cost.bind,Cost.frame,Rack.state,Rack.vault,ownerSet,ret,
      ← show p.src = p.2.1 from rfl,b,Bool.false_eq_true,ite_false]
    simp only [e,Piece.tokens,b,Bool.false_eq_true,ite_false]
    rfl

end GMP.Search.Depot

