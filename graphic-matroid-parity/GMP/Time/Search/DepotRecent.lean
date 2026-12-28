import GMP.Time.Search.DepotTouched

/-!
# A contact with at least one newly admitted endpoint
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

theorem forward_carries {τ f : ℕ} (t : left u₀ = false) (h : a.carries τ f k u₀) :
    a.carries c f k u₀ := by
  cases u₀ with
  | pole => exact False.elim h
  | port i j b k z =>
    obtain ⟨u,⟨v,w,_⟩,l⟩ := h
    have x : b = true := by simpa [left] using t
    exact ⟨u,⟨v,w,.inl x⟩,l⟩
  | gate i j b y r =>
    obtain ⟨u,⟨v,w,_⟩,l⟩ := h
    have x : b = true := by simpa [left] using t
    exact ⟨u,⟨v,w,.inl x⟩,l⟩
  | span => exact h

theorem reaches {Q : Pin → Prop} (h : a.Outlets N l.time l.path l.row Q)
    (w : a.Current p.time ∨ a.Current l.time) (d : Piece.Valid a N p)
    (n : a.tree.leaf i) (r : regionAt a.board a.tree i p.rank)
    (s : a.matched l.path l.row p.rank p.col) (u : ¬a.held l.path i) :
    a.delivers p.time p.rank p.col Q := by
  rcases w with x|x
  · exact (h.full d.rank x n r).mpr ⟨u,s⟩
  obtain ⟨v,m,y⟩ := (h.full d.rank x n r).mpr ⟨u,s⟩
  have e := h.active _ m
  have t := (h.age _ m).mpr (x _ e.home)
  exact ⟨v,m,forward_carries t y⟩

theorem covered (d : Indexed z.site.board N z.site.tree z.map)
    (h : z.site.Outlets N l.time l.path l.row (E l))
    (a : p ∈ z.history) (b : l ∈ z.history) (v : Piece.Valid z.site N p)
    (s : meets z.site p l) (w : z.site.Current p.time ∨ z.site.Current l.time) :
    routed z.site E p l ∨ localPair z p l := by
  obtain ⟨n,r⟩ := d.locate _ v.rank
  by_cases y : z.site.held l.path (z.map p.rank).2
  · have u : stays z.site _ p := ⟨y.2,(seen_point s.1).mpr r⟩
    have t := (stays_path (a:=z.site) s.2.1).mpr y
    refine .inr ⟨(z.map p.rank).2,?_,?_,s,?_⟩
    · rw [current n]; exact kept.mpr ⟨a,u⟩
    · rw [current n]; exact kept.mpr ⟨b,t⟩
    rintro ⟨j,k⟩
    rcases w with q|q
    · exact not_lt.mpr (q _ n.1) j
    exact not_lt.mpr (q _ n.1) k
  exact .inl (reaches h w v n r s.2.2 y)

end GMP.Search.Depot

