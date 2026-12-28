import GMP.Time.Search.DepotWeight

/-!
# Restoring the live storage invariant after a split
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
  (q₀ : Ready g z v r)
  (b₀ : Session.Bound (z.site.expand i w) g.size g.clusters g.height
    (filled z.map z.site.board z.site.tree.count w.1) m idx)

include h q₀

theorem stored (l : (z.site.expand i w).tree.leaf j) :
    (expanded z i w)[j]? =
      some (data (z.site.expand i w) j (keep (z.site.expand i w) j z.history)) := by
  have e : (z.rows.setIfInBounds i vacant).size = z.site.tree.count := by simp [q₀.width]
  rw [expanded,extend_read _ e]
  rcases leaf_cases h.leaf.1 l with ⟨a,r⟩|⟨t,u,rfl⟩
  · rw [ite_eq_right (show ¬(z.site.tree.count ≤ j ∧ j < z.site.tree.count + 5)
        from fun t => (not_le.mpr a.1.2) t.1),Array.getElem?_setIfInBounds,
      ite_eq_right r,Frame.keep h.adjust.toPrefix a.1,Frame.data h.adjust.toPrefix a.1]
    exact q₀.storage j a
  rw [ite_eq_left (show z.site.tree.count ≤ z.site.tree.count+t ∧
      z.site.tree.count+t < z.site.tree.count+5 by omega),h.copied (h.child u)]

theorem limited (l : (z.site.expand i w).tree.leaf j) :
    (labels (z.site.expand i w) j (keep (z.site.expand i w) j z.history)).length ≤
      g.threshold+3 := by
  rcases leaf_cases h.leaf.1 l with ⟨a,_⟩|⟨t,u,rfl⟩
  · rw [Frame.keep h.adjust.toPrefix a.1,Frame.labels h.adjust.toPrefix a.1]
    exact q₀.bound j a
  exact (h.free (h.child u)).le.trans (Nat.le_add_right _ _)

include b₀

theorem ready : Ready g (z.branch i w m idx (expanded z i w)) v r := by
  refine ⟨⟨b₀,Frame.bank h.adjust.toPrefix q₀.bank,q₀.enough,q₀.place,
      fun p y => (Frame.valid h.adjust.toPrefix).mpr (q₀.legal p y),?_⟩,
    fun _ => h.stored q₀,fun _ => h.limited q₀⟩
  have e : (z.rows.setIfInBounds i vacant).size = z.site.tree.count := by simp [q₀.width]
  exact (extend_size _ e _ _).trans (Canopy.Tree.split_count ..).symm

end Cut

end GMP.Search.Depot

