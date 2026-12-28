import GMP.Time.Search.DepotDivide
import GMP.Time.Search.DepotChild

/-!
# The split procedure and its two physical output streams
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

abbrev Command := (Active × ℕ) × ℕ × ℕ
abbrev Opened := Command × Data

def force (z : Opened) : Run Active :=
  let w := z.1.1.1
  let q := (((w.1.1,z.1.1.2),z.1.2),z.2.2)
  Cost.bind (Cost.frame divide (((w.1.2,w.2),z.2.1),q)) fun t =>
  let a := t.1.1
  Cost.bind (Cost.frame Session.update
    ((a.1,a.2.1,t.1.2),t.2,a.2.2)) fun l =>
  let s := l.2.1
  let b := l.1
  Cost.bind (Cost.frame brood
    (s.2.2,((( ((s.1.1,s.2.1),s.1.2), b.1.1),b.1.2),b.2.2,b.2.1,l.2.2))) fun d =>
  let c := d.2.1
  let p := c.1.1
  ret ((((p.1.1,p.2),p.1.2,d.1),c.1.2,c.2),d.2.2.2)

theorem force_checked : Checked Bit force := by
  certify_cost [divide_checked,Session.update_checked,brood_checked]

noncomputable def extra (z : Rack) (i : ℕ) (w : Canopy.Plan) : Relation := fun u v =>
  Session.newRows z.site (z.site.expand i w) u v ∨
  fan (z.site.expand i w) z.site.tree.count (z.entries i) 5 u v

noncomputable def copied (z : Rack) (i : ℕ) (w : Canopy.Plan) (x : Tickets) :=
  issue (z.site.expand i w) z.site.tree.count x (z.entries i) 5

def bill (g : Rates) (a : Site) :=
  2500 + 3690*VEB.layers g.size + 65*a.height + 5*Print.fee a.base a.height +
    (g.threshold+3)*(85194+40*Time.width (g.threshold+3))

def rate (g : Rates) (a : Site) := bill g a / g.threshold + 1

theorem bill_le (h : 0 < g.threshold) (a : Site) :
    bill g a ≤ g.threshold * rate g a := (Nat.lt_mul_div_succ _ h).le

theorem Cut.cost (h : Cut g z i w) :
    132 + (z.tokens i).length*(74+40*Time.width (z.tokens i).length) +
      (2258+3690*VEB.layers g.size+65*z.site.height+5*Print.fee z.site.base z.site.height) +
      (1+5*(18+17024*(z.entries i).length)) + 3 ≤ bill g z.site := by
  have b := Nat.mul_le_mul h.upper (Nat.add_le_add_left
    (Nat.mul_le_mul_left 40 (Time.width_mono h.upper)) 74)
  have c := (z.held i).trans h.upper
  unfold bill
  rw [show 85194+40*Time.width (g.threshold+3) =
      (74+40*Time.width (g.threshold+3))+85120 by omega,Nat.mul_add (g.threshold+3) _ 85120]
  omega

noncomputable def unpacked (z : Rack) (v : Mini.Kit) (r : Vectors.Array2) (x : Tickets)
    (y : Batch) (i N c : ℕ) : Opened :=
  ((((z.withRows (z.rows.setIfInBounds i vacant)).state v r x y,i),N,c),
    data z.site i (z.entries i))

end GMP.Search.Depot

