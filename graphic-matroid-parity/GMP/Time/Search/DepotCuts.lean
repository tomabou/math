import GMP.Time.Search.DepotBill
import GMP.Time.Search.DepotPrecheck

/-!
# Invariants throughout the preparatory splits of a terminal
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

def Clear (g : Rates) (z : Rack) (e : ℕ) :=
  ∀ j, z.site.tree.leaf j → regionAt z.site.board z.site.tree j e →
    (z.tokens j).length < g.threshold

namespace Cut

variable (h : Cut g z i w)
include h

theorem cleared (m : Canopy.Store) (b : VEB.Index) (e : ℕ)
    (t : ∀ j, z.site.tree.leaf j → i ≠ j → regionAt z.site.board z.site.tree j e →
      (z.tokens j).length < g.threshold) : Clear g (settled z i w m b) e := by
  intro j l q
  change (labels (z.site.expand i w) j (keep (z.site.expand i w) j z.history)).length < _
  rcases leaf_cases (v:=w) h.leaf.1 l with ⟨a,n⟩|⟨t',u,rfl⟩
  · rw [Frame.keep h.adjust.toPrefix a.1,Frame.labels h.adjust.toPrefix a.1]
    exact t _ a n ((h.adjust.region a.1.2) ▸
      (show regionAt (z.site.expand i w).board (z.site.expand i w).tree j e from q))
  exact h.free (h.child u)

theorem at_owner (m : Canopy.Store) (b : VEB.Index) (D : Indexed z.site.board N z.site.tree z.map)
    {e : ℕ} (x : (z.map e).2 = i) : Clear g (settled z i w m b) e := by
  refine h.cleared m b e ?_
  intro j p u r
  exact (u (x.symm.trans (D.unique p r))).elim

theorem clock (q : Ready g z v r) (m : Canopy.Store) (b : VEB.Index) :
    (settled z i w m b).okay w.2.1 :=
  ⟨q.child (l:=w) h.leaf h.balance h.now.1,h.now.2⟩

end Cut

inductive Cuts (g : Rates) (c : ℕ) (z : Rack) (x : Tickets) (y : Batch) :
    Rack → Tickets → Batch → Prop where
  | nil : Cuts g c z x y z x y
  | step {a : Rack} {u : Tickets} {v : Batch} {i : ℕ} {w : Canopy.Plan} {b : Batch} (m : Canopy.Store) (idx : VEB.Index) :
      Cuts g c z x y a u v → Cut g a i w → w.2.1 = c → Added v b (extra a i w) →
      Cuts g c z x y (settled a i w m idx) (copied a i w u) b

namespace Cuts
variable {x' : Tickets} {y₀ y₁ : Batch} {s : Rack}
  (h : Cuts g c z x y₀ z' x' y₁)
include h

theorem board : z'.site.board = z.site.board := by induction h <;> first | rfl | assumption

theorem film : z'.site.film = z.site.film := by induction h <;> first | rfl | assumption

theorem count : z.site.tree.count ≤ z'.site.tree.count := by
  induction h with
  | nil => exact le_rfl
  | step _ _ _ q _ _ ih => exact ih.trans q.adjust.count

theorem clear {e : ℕ} (u : Clear g z e) : Clear g z' e := by
  induction h with
  | nil => exact u
  | step _ _ _ q _ _ ih => exact q.cleared _ _ _ (fun _ l _ => ih _ l)

theorem valid : Piece.Valid z'.site N p ↔ Piece.Valid z.site N p := by
  induction h with
  | nil => rfl
  | step _ _ _ q _ _ ih => exact (Frame.valid q.adjust.toPrefix).trans ih

end Cuts

end GMP.Search.Depot

