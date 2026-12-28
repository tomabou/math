import GMP.Time.Search.DepotTax

/-!
# One online directory with physical rows and a logical arrival sequence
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
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

abbrev Pocket := Session.Page × Rows
abbrev Vault := Session.Pad × Bank × Rows
abbrev Active := Vault × Logs

structure Rack where
  site : Site
  canopy : Canopy.Store
  book : VEB.Index
  map : Parcel.Directory
  rows : Rows
  history : List Piece

structure Rates where
  size : ℕ
  clusters : ℕ
  height : ℕ
  threshold : ℕ
  slots : ℕ

namespace Rack

variable (z : Rack)

def pocket : Pocket := ((z.canopy,z.book),z.rows)

def vault (v : Mini.Kit) (r : Vectors.Array2) : Vault :=
  (Session.pad z.site z.canopy z.book,(v,r),z.rows)

def state (v : Mini.Kit) (r : Vectors.Array2) (x : Tickets) (y : Batch) : Active :=
  (z.vault v r,x,y)

noncomputable def entries (i : ℕ) := keep z.site i z.history

noncomputable def tokens (i : ℕ) := labels z.site i (z.entries i)

def okay (c : ℕ) := z.site.Current c ∧ ∀ p ∈ z.history, p.time < c

def withRows (u : Rows) : Rack := {z with rows := u}
def withPiece (u : Rows) (p : Piece) : Rack :=
  {z with rows := u,history := z.history++[p]}

def branch (i : ℕ) (w : Canopy.Plan) (m : Canopy.Store)
    (b : VEB.Index) (u : Rows) : Rack :=
  ⟨z.site.expand i w,m,b,Atlas.filled z.map z.site.board z.site.tree.count w.1,u,z.history⟩

end Rack

structure Open (g : Rates) (z : Rack) (v : Mini.Kit) (r : Vectors.Array2) : Prop
    extends Session.Bound z.site g.size g.clusters g.height z.map z.canopy z.book where
  bank : Piece.Loaded z.site g.clusters g.slots v r
  enough : 16 ≤ g.threshold
  place : g.threshold + 4 ≤ g.slots
  legal : ∀ p ∈ z.history, Piece.Valid z.site g.size p
  width : z.rows.size = z.site.tree.count

structure Ready (g : Rates) (z : Rack) (v : Mini.Kit) (r : Vectors.Array2) : Prop
    extends Open g z v r where
  storage : ∀ i, z.site.tree.leaf i → z.rows[i]? = some (data z.site i (z.entries i))
  bound : ∀ i, z.site.tree.leaf i → (z.tokens i).length ≤ g.threshold+3

variable {g : Rates} {z : Rack}

theorem Open.row (h : Open g z v r) (w : z.site.tree.node i) :
    Locker.Ready z.site g.size g.clusters g.height g.slots i z.canopy v r :=
  ⟨h.given w,h.bank⟩

theorem Rack.held (z : Rack) (i : ℕ) :
    (z.entries i).length ≤ (z.tokens i).length :=
  labels_ge (fun _ l => (kept.mp l).2)

theorem Rack.large (z : Rack) (u : 0 < (z.tokens i).length) : z.site.large i := by
  obtain ⟨e,m⟩ := List.length_pos_iff_exists_mem.mp u
  obtain ⟨p,w,_⟩ := List.mem_flatMap.mp m
  exact (kept.mp w).2.1

end GMP.Search.Depot

