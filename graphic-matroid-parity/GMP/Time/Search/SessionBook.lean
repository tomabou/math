import GMP.Time.Search.AtlasInstall

/-!
# Physical storage and simultaneous lookup at one first-coordinate site
-/

namespace GMP.Search.Wire.Session

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Parcel
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store} {b : VEB.Index} {o : Directory} {c f : ℕ}

abbrev Page := Canopy.Store × VEB.Index
abbrev Pad := (Store × Film) × Page

def pad (a : Site) (m : Canopy.Store) (b : VEB.Index) : Pad :=
  ((a.board,a.film),m,b)

structure Bound (a : Site) (N K H : ℕ) (o : Directory) (m : Canopy.Store) (b : VEB.Index) : Prop
    extends Print.Set a N K H m where
  index : Indexed a.board N a.tree o
  recordsAt : VEB.Maps b (VEB.layers N) o
  columns : 0 < a.height
  room : roof H < 2^a.height
  sync : a.Synchronous

namespace Bound

variable (g : Bound a N K H o m b)
include g

theorem contained (p : validInk N q) : Atlas.contained N (marks a.board q) :=
  fun _ _ => mark_valid g.valid.graphic p (item_listed ..)

theorem owner (t : GMP.Cluster.Valid N f) :
    (Fast.owner (b,f)).1 = (b,(o f).2) ∧ (Fast.owner (b,f)).2 ≤ 92+151*VEB.layers N :=
  Fast.owner_spec g.recordsAt t

theorem owners (p : validInk N q) :
    let w := marks a.board q
    (Fast.owners (b,w)).1 = (b,Fast.names o w) ∧
    (Fast.owners (b,w)).2 ≤ 372+604*VEB.layers N ∧
    Print.Owners (K:=K) (H:=H) a N q (Fast.names o w) := by
  obtain ⟨eq,cost⟩ := Fast.owners_spec g.recordsAt (g.contained p)
  refine ⟨eq,cost,Print.Owners.of_index g.toSet g.index ?_⟩
  intro t h
  rw [Fast.names_eq]
  obtain ⟨u,v⟩ := g.index.locate _ (g.contained p t h)
  exact ⟨g.valid.tiling,u,h,v,g.columns,
    (g.valid.tiling.cap g.valid.layout u.1).trans_lt g.room⟩

end Bound

end GMP.Search.Wire.Session

