import GMP.Time.Search.DepotRefine

/-!
# All newly allocated children start below the next split threshold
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

namespace Cut

variable (h : Cut g z i w)
include h

theorem bound_child (v : z.site.created (z.site.expand i w) j)
    (u : (z.site.expand i w).large j) :
    6*(labels (z.site.expand i w) j (z.entries i)).length ≤ 5*g.threshold := by
  rw [inherited_mass (i:=i) (a:=z.site) (b':=z.site.expand i w) (j:=j) rfl (h.inside v)]
  obtain ⟨t,l,rfl⟩ := (Site.created_iff h.leaf.1).mp v
  have e : (z.site.expand i w).place (z.site.tree.count+t) = Parcel.part w.1 t := by
    simp only [Site.place,Site.expand,Canopy.Tree.shape,Canopy.Tree.entered _ _ _ l]
    rfl
  rw [Site.large,e] at u
  have c := h.balance.balanced t l u
  change 3 * Parcel.mass (region z.site.board (Parcel.part w.1 t)) (z.tokens i : Multiset ℕ) ≤ 2 * (z.tokens i).length at c
  simp only [Site.expand,new_region l]
  have r := h.upper
  have y := h.enough
  unfold Rack.tokens at c r
  omega

theorem free (v : z.site.created (z.site.expand i w) j) :
    (labels (z.site.expand i w) j (keep (z.site.expand i w) j z.history)).length < g.threshold := by
  have e := tax_zero g.threshold (z.site.expand i w) j (z.entries i) (h.bound_child v)
  rw [h.copied v] at e
  simp only [excess,data,List.size_toArray] at e
  have := h.enough
  omega

theorem extended (u : Rows) (e : t ≤ 5) :
    tax g.threshold (Locker.extend (z.site.expand i w) z.site.tree.count u (z.entries i) t) =
      tax g.threshold u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Locker.extend,push_tax,tax_zero g.threshold (z.site.expand i w) (z.site.tree.count+t) (z.entries i) (h.bound_child (h.child e)),
      Nat.add_zero,ih (Nat.le_of_succ_le e)]

end Cut

noncomputable def expanded (z : Rack) (i : ℕ) (w : Canopy.Plan) : Rows :=
  Locker.extend (z.site.expand i w) z.site.tree.count
    (z.rows.setIfInBounds i vacant) (z.entries i) 5

theorem Cut.release (h : Cut g z i w) (q : Ready g z v r) :
    tax g.threshold (expanded z i w)+g.threshold ≤ tax g.threshold z.rows := by
  rw [expanded,h.extended _ le_rfl]
  apply tax_release (q.storage i h.leaf)
  simpa [data,Rack.tokens] using h.heavy

end GMP.Search.Depot

