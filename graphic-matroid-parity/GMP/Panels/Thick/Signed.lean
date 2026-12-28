import GMP.Panels.Thick.Total
import GMP.Cords.Tickets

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


/-- The sign on each of the four coordinates is determined by the
row parity. This statement also constrains unused slots. -/
def Signed (F : Device W E₀) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {B : h.Bag} {d : F.D} {y : F.Y} {rank : ℕ → ℕ}
      {b : Bool} {e : h.Badge} {u : Plugs.Units},
    Base h L P → F.Known h d → F.Good B rank y → Allowed B b e u → ∀ w : W,
    let z := (F.coordinates.run (((h.stems L a.rows P w,d),y),request b e u)).1.2
    let flag := decide (h.rank e.row % 2 = 0)
    Cords.Uniform z.1 flag ∧ Cords.Uniform z.2 flag

end GMP.Panels.Thick

