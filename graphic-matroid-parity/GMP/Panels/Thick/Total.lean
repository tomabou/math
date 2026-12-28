import GMP.Panels.Thick.Near

namespace GMP.Panels.Thick

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts


/-- Ownership and the uniform coordinate bound hold even outside the
semantic domain of the coordinate formula. This permits a data
structure to issue lookups on padding rows while preserving the
historical arrays for subsequent queries. -/
structure Total (F : Device W E₀) (fee : ℕ → ℕ) : Prop where
  dates : Cell Bit F.Y
  static : Cell Bit F.D
  query : ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {B : h.Bag} {d : F.D} {y : F.Y} {rank : ℕ → ℕ},
    Base h L P → F.Known h d → F.Good B rank y → ∀ (w : W) (q : Query),
    let z : ShelfDay W F.D F.Y := ((h.stems L a.rows P w,d),y)
    let v := F.coordinates.run (z,q)
    v.1.1 = z ∧ v.2 ≤ fee n

end GMP.Panels.Thick

