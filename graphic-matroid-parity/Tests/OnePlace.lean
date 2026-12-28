import Tests.ExclusiveRun

/-!
# An exact alternative for every ordered pair of pieces

A witness specifies the entire directed path or the archive row.
Membership of both pieces in the same row alone would not suffice.
The edge must also pass the freshness test.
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
variable {a : Site} {K N H i j t c : ℕ} {g : Rates} {x x' : Tickets}
    {y y₀ y₁ : Batch} {E F : Posts} {z z' : Rack} {w : Canopy.Plan}
    {idx : VEB.Index} {p l o : Piece} {v : Mini.Kit}
    {r : Vectors.Array2} {Q : Pin → Prop}

/-- An assignment in the simple graph, with repeated records ignored. -/
def Place (z : Rack) (E : Posts) (p l : Piece) : List Pin ⊕ ℕ → Prop
  | .inl xs => Site.Simple.Via z.site (E p) (E l) xs
  | .inr i => AtRow z p l i

namespace Exclusive

variable (h : Exclusive g z E) (m : p ∈ z.history) (n : l ∈ z.history)
  (d : p.src = true) (e : l.src = false)
include h m n d e

theorem recorded :
    meets z.site p l ↔ ∃ w, Place z E p l w := by
  have s := h.source m d
  have r := (h.valid _ m).rank
  rw [h.toWired.assigned m n d e]
  constructor
  · rintro (⟨v,t,b⟩|⟨i,a⟩)
    · obtain ⟨xs,x⟩ := (Site.Simple.Route.exists_iff h.good s.toInlets r.2).mpr b
      exact ⟨.inl xs,v,t,x⟩
    exact ⟨.inr i,a⟩
  rintro ⟨xs|i,w⟩
  · obtain ⟨v,t,b⟩ := w
    exact .inl ⟨_,t,b.live h.good s.toInlets r.2⟩
  exact .inr ⟨_,w⟩

theorem one {u v : List Pin ⊕ ℕ} (x : Place z E p l u) (y : Place z E p l v) :
    u = v := by
  have s := h.source m d
  have r := (h.valid _ m).rank
  have k := h.separate _ m _ n
  have off : ∀ {xs i}, Place z E p l (.inl xs) → Place z E p l (.inr i) → False := by
    rintro xs i ⟨v,t,b⟩ a
    exact k.apart a ⟨_,t,b.live h.good s.toInlets r.2⟩
  rcases u with xs|i <;> rcases v with ys|j
  · obtain ⟨t,a⟩ := h.index.locate _ r
    exact congrArg _ (Site.Simple.via_unique h.good s (h.sink n e) r t a x y)
  · exact (off x y).elim
  · exact (off y x).elim
  exact congrArg _ (k.same x y)

/-- Every contact has one location, and every location gives a
contact. This holds for every history certified by `Exclusive.run`. -/
theorem iff_one :
    meets z.site p l ↔ ∃! w, Place z E p l w := by
  rw [h.recorded m n d e]
  exact ⟨fun ⟨w,q⟩ => ⟨w,q,fun _ a => h.one m n d e a q⟩,ExistsUnique.exists⟩

end Exclusive

end GMP.Search.Depot
