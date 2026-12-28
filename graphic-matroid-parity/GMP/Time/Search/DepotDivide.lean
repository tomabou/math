import GMP.Time.Search.DepotRefine

/-!
# Selecting all new shapes directly from the marks held at a row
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

abbrev Task := ((Session.Pad × ℕ) × ℕ × ℕ) × Array ℕ

def divide (z : Task) : Run (Session.Pad × ℕ × Canopy.Plan) :=
  let p := z.1.1.1
  let i := z.1.1.2
  Cost.bind (Canopy.row (p.2.1,i)) fun l =>
  Cost.bind (Cost.frame Parcel.divide
    (((p.1.2,p.2),i,z.1.2.2),((p.1.1,z.1.2.1),l.1),z.2)) fun t =>
  ret (((t.2.1,t.1.1.1),t.1.1.2),t.1.2.1,t.2.2,t.1.2.2,0,0)

theorem divide_checked : Checked Bit divide := by
  certify_cost [Canopy.row_expr,Parcel.divide_checked]

attribute [local irreducible] Parcel.divide

theorem divide_spec (h : Ready g z v r) (l : z.site.tree.leaf i)
    (m : g.threshold ≤ (z.tokens i).length) (t : z.okay c) :
    ∃ w d, divide ((((z.vault v r).1,i),g.size,c),(z.tokens i).toArray) =
      (((z.vault v r).1,i,w),d) ∧ Cut g z i w ∧ w.2.1 = c ∧
      d ≤ 132 + (z.tokens i).length*(74+40*Time.width (z.tokens i).length) := by
  have p : 0 < (z.tokens i).length := (show 0 < g.threshold from lt_of_lt_of_le (by decide) h.enough).trans_le m
  obtain ⟨e,b,d⟩ := Parcel.divide_spec (a:=(z.tokens i).toArray)
    h.valid.layout (h.valid.tiling.valid i l.1) (z.large p) (by simpa) (by
      exact fun k t => Piece.labels_mem (a:=z.site) (i:=i) (L:=z.entries i) (e:=k) t)
  let q := Parcel.divide (((z.site.board,g.size),z.site.tree.shape i),(z.tokens i).toArray)
  refine ⟨(q.1.2,c,0,0),1+(q.2+0+1)+1,?_,⟨h.valid.tiling,l,z.large p,m,h.bound i l,
    h.enough,?_,t⟩,rfl,?_⟩
  · simp only [Rack.vault,Session.pad,divide,Cost.bind,Cost.frame,h.records.row l.1.2,ret,
      Canopy.Tree.shape] at e ⊢
    rw [e]
    rfl
  · exact b
  simp only [List.size_toArray] at d
  exact (show 1+(q.2+0+1)+1 ≤ _ by unfold q; omega)

end GMP.Search.Depot

