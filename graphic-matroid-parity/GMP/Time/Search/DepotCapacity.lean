import GMP.Time.Search.DepotComplete

/-!
# A hard capacity bound including all retired graphs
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

def Small (g : Rates) (z : Rack) := ∀ i, (archive z i).length ≤ g.threshold+3

theorem Ready.small_now (h : Ready g z v r) (l : z.site.tree.leaf i) :
    (archive z i).length ≤ g.threshold+3 := by
  rw [current l]
  exact (z.held i).trans (h.bound i l)

theorem Small.fresh (g₀ : Small g z) (h : Ready g (z.withPiece u p) v r)
    (e : z.site.Current p.time) : Small g (z.withPiece u p) := by
  intro j
  by_cases t : z.site.tree.leaf j
  · exact h.small_now t
  rw [fresh_archive (z:=z) h.valid.tiling.proper e,ite_eq_right t,List.append_nil]
  exact g₀ j

theorem Cut.small (h : Cut g z i w) (g₀ : Small g z) (m : Canopy.Store) (b : VEB.Index) :
    Small g (settled z i w m b) := by
  intro j
  by_cases n : z.site.tree.node j
  · rw [h.archive_old n]; exact g₀ j
  by_cases l : (settled z i w m b).site.tree.node j
  · have t : z.site.created (z.site.expand i w) j := ⟨l,n⟩
    rw [current (z:=settled z i w m b) (h.adjust.child_leaf j t)]
    exact ((settled z i w m b).held _).trans
      ((h.free t).le.trans (Nat.le_add_right _ _))
  rw [inactive l]
  exact Nat.zero_le _

variable {x' : Tickets} {y₀ y₁ : Batch}

theorem Cuts.small (h : Cuts g c z x y₀ z' x' y₁) (b : Small g z) : Small g z' := by
  induction h with
  | nil => exact b
  | step _ _ _ e _ _ ih => exact e.small ih _ _

theorem Admits.small (a : Admits g p z x y₀ z' x' y₁)
    (b : Small g z) (h : Ready g z' v r) : Small g z' := by
  cases a with
  | add _ _ c z₀ _ _ => exact (c.small b).fresh h z₀.1

theorem Small.room (s : Small g z) (h : Ready g z v r) (i : ℕ) :
    (archive z i).length < g.slots :=
  (s i).trans_lt (Nat.lt_of_succ_le h.place)

theorem Small.legal (h : Ready g z v r) (m : p ∈ archive z i) :
    Piece.Valid z.site g.size p ∧ Mini.Allowed g.slots (Piece.copy z.site i p) := by
  have a := h.legal p (archived.mp m).1
  exact ⟨a,a.allowed h.positive h.bank.width i⟩

end GMP.Search.Depot

