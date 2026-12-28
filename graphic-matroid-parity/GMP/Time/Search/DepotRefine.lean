import GMP.Time.Search.DepotPage

/-!
# Properties transferred to an old or to an inherited row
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

namespace Frame

variable (h : a.Prefix b)
include h

theorem valid : Piece.Valid b N p ↔ Piece.Valid a N p := by
  constructor
  · intro w
    exact ⟨h.col ▸ w.col,h.row ▸ w.site,w.rank,w.ink⟩
  intro w
  exact ⟨h.col.symm ▸ w.col,h.row.symm ▸ w.site,w.rank,w.ink⟩

theorem stays (l : a.tree.node i) : Piece.stays b i p ↔ Piece.stays a i p := by
  simp only [Piece.stays,Site.large,seen,Atlas.marked,noted,regionAt,h.shape _ l.2,h.place l.2,h.board]

theorem keep (l : a.tree.node i) (L : List Piece) :
    Piece.keep b i L = Piece.keep a i L := by
  unfold Piece.keep
  refine List.filter_congr fun x _ => ?_
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact stays h l

theorem labels (l : a.tree.node i) (L : List Piece) : Piece.labels b i L = Piece.labels a i L := by
  unfold Piece.labels spots take
  rw [h.place l.2,h.board]

theorem data (l : a.tree.node i) (L : List Piece) :
    Locker.data b i L = Locker.data a i L := by
  unfold Locker.data
  rw [labels h l]

theorem note (l : a.tree.node i) : Locker.note b i = Locker.note a i := by
  funext p
  simp only [Locker.note,Piece.copy,h.site,h.board,h.film,h.birth _ l.2]

theorem bank (q : Loaded a K n v r) : Loaded b K n v r := by
  refine ⟨q.kit,?_,?_⟩
  · rw [h.film]; exact q.masks
  unfold Site.base; rw [h.film]; exact q.width

end Frame

structure Cut (g : Rates) (z : Rack) (i : ℕ) (w : Canopy.Plan) : Prop where
  tile : Tiling z.site.board g.clusters g.height z.site.tree
  leaf : z.site.tree.leaf i
  large : z.site.large i
  heavy : g.threshold ≤ (z.tokens i).length
  upper : (z.tokens i).length ≤ g.threshold+3
  enough : 16 ≤ g.threshold
  balance : Parcel.Balanced z.site.board g.clusters g.height (z.site.tree.shape i)
    (z.tokens i : Multiset ℕ) w.1
  now : z.okay w.2.1

namespace Cut

variable (h : Cut g z i w)
include h

theorem adjust : z.site.Refines (z.site.expand i w) := Site.refinement h.tile h.leaf h.balance

theorem parent (v : z.site.created (z.site.expand i w) j) :
    (z.site.expand i w).tree.parent j = i := by
  obtain ⟨t,u,rfl⟩ := (Site.created_iff h.leaf.1).mp v
  simp only [Site.expand,Canopy.Tree.parent,Canopy.Tree.entered _ _ _ u]

theorem child (l : j < 5) : z.site.created (z.site.expand i w) (z.site.tree.count+j) :=
  (Site.created_iff h.leaf.1).mpr ⟨j,l,rfl⟩

theorem inside (v : z.site.created (z.site.expand i w) j) (e : ℕ) :
    regionAt (z.site.expand i w).board (z.site.expand i w).tree j e →
      regionAt z.site.board z.site.tree i e := by
  have y := h.adjust.inside j v e
  rw [h.parent v] at y
  exact y

theorem held (v : z.site.created (z.site.expand i w) j)
    (p' : Piece.stays (z.site.expand i w) j p) : Piece.stays z.site i p := by
  obtain ⟨_,t,d,s⟩ := p'
  exact ⟨h.large,t,d,h.inside v _ s⟩

theorem copied (v : z.site.created (z.site.expand i w) j) :
    keep (z.site.expand i w) j (z.entries i) = keep (z.site.expand i w) j z.history := by
  rw [Rack.entries,keep,keep,List.filter_filter]
  refine List.filter_congr fun p _ => ?_
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨And.left,fun s => ⟨s,h.held v s⟩⟩

end Cut

end GMP.Search.Depot

