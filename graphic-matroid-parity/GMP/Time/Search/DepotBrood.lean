import GMP.Time.Search.DepotForce

/-!
# The five-child traversal at the actual post-split storage state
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

abbrev Pop := (z : Rack) → (i : ℕ) → (w : Canopy.Plan) → Canopy.Store → VEB.Index → Rack

noncomputable def settled : Pop := fun z i w m idx =>
  z.branch i w m idx (expanded z i w)

abbrev LoadedAfter (g : Rates) (z : Rack) (i : ℕ) (w : Canopy.Plan)
    (m : Canopy.Store) (idx : VEB.Index) :=
  Session.Bound (z.site.expand i w) g.size g.clusters g.height
    (filled z.map z.site.board z.site.tree.count w.1) m idx

theorem Cut.traverse (h : Cut g z i w) (g₀ : Ready g z v r) (b₀ : LoadedAfter g z i w m idx)
    (x : Tickets) (y : Batch) :
    ∃ y' d, brood (Locker.work (z.site.expand i w) m v r (z.rows.setIfInBounds i vacant)
      (z.entries i) x y) =
      (Locker.work (z.site.expand i w) m v r (expanded z i w)
        (z.entries i) (Depot.copied z i w x) y',d) ∧
      Added y y' (fan (z.site.expand i w) z.site.tree.count (z.entries i) 5) ∧
      d+y'.size+(Depot.copied z i w x).size ≤
        y.size+x.size+1+5*(18+17024*(z.entries i).length) := by
  have q : ∀ j < 5, Locker.Ready (z.site.expand i w) g.size g.clusters g.height
      g.slots (z.site.tree.count+j) m v r :=
    fun _ u => ⟨b₀.given (h.child u).1,Frame.bank h.adjust.toPrefix g₀.bank⟩
  have s : ∀ p ∈ z.entries i, Piece.Valid (z.site.expand i w) g.size p :=
    fun p t => (Frame.valid h.adjust.toPrefix).mpr (g₀.legal p (kept.mp t).1)
  exact brood_steps q s (u:=z.rows.setIfInBounds i vacant) (by simp [g₀.width]) x y

end GMP.Search.Depot

