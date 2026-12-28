import GMP.Panels.Thick.Total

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


/-- The input data of the coordinate routine are returned unchanged on
every possible argument, including padding, stale rows and malformed kits. -/
def Transparent (F : Device W E₀) : Prop :=
  ∀ z, (F.coordinates.run z).1.1 = z.1

theorem Transparent.checked {F : Device W E₀} (t : Transparent F) :
    Checked Bit (fun z => GMP.Reduction.ArrayCode.keep z
      ((F.coordinates.run z).1.2,(F.coordinates.run z).2)) := by
  have k := F.coordinates.checked.keep (tag := Prod.snd) (by certify_cost) (.snd .arg)
  have out := k.output (q := fun v => ((v.2.1,v.1),v.2.2)) (by certify_cost)
  unfold Transparent at t
  simpa only [Cost.keep,t,Prod.mk.eta,GMP.Reduction.ArrayCode.keep] using out

end GMP.Panels.Thick
