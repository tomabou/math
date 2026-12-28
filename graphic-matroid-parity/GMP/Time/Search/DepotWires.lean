import GMP.Time.Search.DepotCapacity

/-!
# A single certificate for the directed and the miniature incidences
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
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {u₀ u₁ : Pin} {x' : Tickets} {y₀ y₁ y₂ : Batch} {E F : Piece → Pin → Prop} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y : Pattern}  {q : Ink} {x : Tickets} {y' : Batch}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c n : ℕ} {f : Four} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

abbrev Posts := Piece → Pin → Prop

def localPair (z : Rack) (p q : Piece) :=
  ∃ i, p ∈ archive z i ∧ q ∈ archive z i ∧ Piece.edge z.site i p q

def routed (a : Site) (E : Posts) (p q : Piece) :=
  a.delivers p.time p.rank p.col (E q)

def direct (z : Rack) (E : Posts) : Relation :=
  fun u v => z.site.fixed u v ∨ ∃ p ∈ z.history, posting p (E p) u v

structure Wired (g : Rates) (z : Rack) (E : Posts) : Prop where
  good : z.site.Valid g.size g.clusters g.height
  index : Indexed z.site.board g.size z.site.tree z.map
  valid : ∀ p ∈ z.history, Piece.Valid z.site g.size p
  links : ∀ p ∈ z.history, Joined z.site g.size p (E p)
  cover : ∀ ⦃p q⦄, p ∈ z.history → q ∈ z.history → meets z.site p q →
    routed z.site E p q ∨ localPair z p q

theorem Wired.inlet (h : Wired g z E) (m : p ∈ z.history) (d : p.src = true) :
    z.site.Inlets p.time p.rank p.col (E p) := by
  simpa [Joined,d] using h.links p m

theorem Wired.outlet (h : Wired g z E) (m : p ∈ z.history) (d : p.src = false) :
    z.site.Outlets g.size p.time p.path p.row (E p) := by
  simpa [Joined,d] using h.links p m

theorem Wired.active (h : Wired g z E) (m : p ∈ z.history)
    (q : E p u₀) : z.site.live u₀ := by
  cases s : p.src with
  | true => exact Site.energized ((h.inlet m s).legal _ q)
  | false => exact (h.outlet m s).active _ q

theorem Wired.assigned (h : Wired g z E) (m : p ∈ z.history) (n : l ∈ z.history)
    (d : p.src = true) (e : l.src = false) :
    meets z.site p l ↔ routed z.site E p l ∨ localPair z p l := by
  refine ⟨h.cover m n,?_⟩
  rintro (q|⟨_,_,_,a,_⟩)
  · exact ⟨d,e,(h.outlet n e).sound (h.valid _ m).rank q⟩
  exact a

variable {s : Store} {h : ℕ} {f' : Film}

theorem initial_wired (u : Ready g (initial s g.clusters f' h m idx) v r) :
    Wired g (initial s g.clusters f' h m idx) (fun _ _ => False) :=
  ⟨u.valid,u.index,u.legal,(fun _ l => nomatch l),fun _ _ l => nomatch l⟩

end GMP.Search.Depot

