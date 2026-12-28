import GMP.Time.Search.DepotWritten

/-!
# The ticket subsequences of a complete admission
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

theorem visited_iff (h : Indexed z.site.board N z.site.tree z.map)
    (g : Incidence z.site.board N) (d : Piece.Valid z.site N p)
    (j : ℕ) : Visited (ownerSet z p) 4 j ↔ z.site.tree.leaf j ∧ seen z.site j p := by
  constructor
  · rintro ⟨t,u,rfl⟩
    rw [ownerSet,Fast.names_eq]
    obtain ⟨n,r⟩ := h.locate _ (d.tidy g _ u)
    exact ⟨n,t,u,r⟩
  rintro ⟨n,t,u,r⟩
  exact ⟨t,u,(Fast.names_eq ..).trans (h.unique n r)⟩

theorem cards_new (h : Indexed z.site.board N z.site.tree z.map)
    (g : Incidence z.site.board N) (t : z.site.tree.Proper)
    (d : Piece.Valid z.site N p) (q : z.site.Current p.time) (u : Rows) (j : ℕ) :
    cards (z.withPiece u p) j = cards z j ++ (if Visited (ownerSet z p) 4 j then
      (keep z.site j [p]).map (note z.site j) else []) := by
  rw [cards,cards,fresh_archive t q,List.map_append]
  simp only [Rack.withPiece]
  by_cases b : Visited (ownerSet z p) 4 j
  · rw [ite_eq_left b,ite_eq_left ((visited_iff h g d j).mp b).1]
  rw [ite_eq_right b]
  by_cases l : z.site.tree.leaf j
  · have m : ¬stays z.site j p := fun a => b ((visited_iff h g d _).mpr ⟨l,a.2⟩)
    rw [ite_eq_left l,keep_one,ite_eq_right m,List.map_nil]
  rw [ite_eq_right l,List.map_nil]

theorem written_one (h : Ready g (z.withPiece u p) v r) (e : z.site.Current p.time)
    (x : Tickets) :
    Written z (z.withPiece u p) x (draft z p (ownerSet z p) x 4) := by
  have a : Piece.Valid z.site g.size p := h.legal p (by simp [Rack.withPiece])
  refine ⟨rfl,draft_prefix ..,?_,?_⟩
  · intro l q j
    rw [line_append,line_draft,← List.append_assoc,← line_append,
      cards_new (z:=z) h.index h.valid.graphic h.valid.tiling.proper a e]
    change line z.site.site j _ ++ (if z.site.site = z.site.site ∧ _ then _ else _) = _
    rw [q]
    simp
  intro s j n
  rw [line_draft]
  simp [n]

theorem Admits.written {x' : Tickets} {y₀ y₁ : Batch}
    (a : Admits g p z x y₀ z' x' y₁) (h : Ready g z' v r) :
    Written z z' x x' := by
  cases a with
  | add _ _ e t _ _ => exact e.written.trans (written_one h t.1 _)

end GMP.Search.Depot

