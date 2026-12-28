import GMP.Time.Search.DepotDispatch

/-!
# Atomic registration into all open owners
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

def deposit (z : Active × Piece × Four) : Run Active :=
  let w := z.1.1
  let a := w.1
  let c := ((((a.1.1,a.2.1),a.1.2),w.2.1),w.2.2)
  Cost.bind (Cost.frame distribute (a.2.2,(c,z.1.2),z.2)) fun u =>
  let b := u.2.1
  let p := b.1.1
  ret ((((p.1.1,p.2),p.1.2,u.1),b.1.2,b.2),u.2.2)

theorem deposit_checked : Checked Bit deposit := by certify_cost [distribute_checked]

attribute [local irreducible] dispatch

theorem dispatch_series (h : Ready g z v r) (a : Piece.Valid z.site g.size p)
    (e : OwnerList z p f) (x : Tickets) (y : Batch) (w : t ≤ 4) :
    ∃ u y' d, Cost.loop t (fun j s => dispatch (j,s)) (place z v r z.rows p f x y) =
      (place z v r u p f (draft z p f x t) y',d) ∧ Packed z p f t u ∧
      Added y y' mute ∧ d + rent g z u (draft z p f x t) y' ≤
        due g z x y + 1 + t*(17072 + 24*rate g z.site) := by
  induction t with
  | zero =>
    refine ⟨z.rows,y,1,rfl,Packed.start h p f,same y,?_⟩
    simp [rent,due,draft,credit,Nat.add_comm]
  | succ t ih =>
    obtain ⟨u,l,d,o,q,k,c⟩ := ih (Nat.le_of_succ_le w)
    obtain ⟨u',b',m,o',q',k',c'⟩ := dispatch_step h a e l x w q
    refine ⟨u',b',d+m+2,?_,q',k.join k' (by simp [mute]),?_⟩
    · rw [Cost.loop_succ,o]
      simp only [o']
    rw [Nat.succ_mul]
    omega

theorem deposit_spec (h : Ready g z v r) (a : Piece.Valid z.site g.size p)
    (e : OwnerList z p f) (c : allClear g z (p.tokens z.site.board) 4)
    (x : Tickets) (y : Batch) :
    ∃ u y' d, deposit (z.state v r x y,p,f) =
      ((z.withPiece u p).state v r (draft z p f x 4) y',d) ∧
      Ready g (z.withPiece u p) v r ∧ Added y y' mute ∧
      d+due g (z.withPiece u p) (draft z p f x 4) y' ≤
        due g z x y + 68291 + 96*rate g z.site := by
  obtain ⟨u,y',d,t,w,q,m⟩ := dispatch_series h a e x y le_rfl
  refine ⟨u,y',d+0+1+0+1,?_,h.register a e c w,q,?_⟩
  · unfold place cabinet at t
    simp only [deposit,Rack.state,Rack.vault,Rack.withPiece,Session.pad,Cost.frame,Cost.bind,
      distribute,t,ret]
  change _ + rent g z u (draft z p f x 4) y' ≤ _
  omega

end GMP.Search.Depot

