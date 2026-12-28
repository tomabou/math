import GMP.Panels.Thick.Interface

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


/-! The near regime uses the same four coordinates. It forms the long
entry by replaying the physical Schur complement, so that operation is
not part of this interface. The extra radix factor is paid only at the
daily refresh. -/

def radix (n : ℕ) := 2^(Time.width n/8+1)

structure NearAccurate (F : Device W E₀) (ask : Shelf.Get W) (c : ℕ)
    (reader : E₀ → Digit) (p r : ℕ)
    (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points) (w : W) : Prop where
  init : ∃ d, (F.init.run (h.stems L a.rows P w,k)).1 = (h.stems L a.rows P w,d) ∧
    F.Known h d ∧ (F.init.run (h.stems L a.rows P w,k)).2 ≤ F.coefficient * (Time.width n+1) * m
  prepare : ∀ {B : h.Bag} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
      {d : F.D} {a₀ : Axis.Tape} {q : Delta.Room W} {e : E₀} {rot rank : ℕ → ℕ},
    F.Known h d → T.Travels true B ℓ → T.Recorded B.days a₀ →
    Delta.State B true ask c q →
    Tour.Realizes G B.activeAt rot rank →
    Tour.ReadsRank (Tour.room n m) (price p r n) (reader e) rank →
    let z : Today W F.D E₀ := ((h.stems L a.rows P w,d),q,a₀,B.days,e)
    ∃ y, (F.prepare.run z).1 = (z,y) ∧ F.Good B rank y ∧
      (F.prepare.run z).2 ≤ F.cost n * radix n * (B.days * (k+1) + 1)
  coordinates : ∀ {B : h.Bag} {d : F.D} {y : F.Y} {rank : ℕ → ℕ}
      {b : Bool} {e : h.Badge} {u : Plugs.Units},
    F.Known h d → F.Good B rank y → Allowed B b e u →
    let z : ShelfDay W F.D F.Y := ((h.stems L a.rows P w,d),y)
    let v := F.coordinates.run (z,request b e u)
    v.1.1 = z ∧ Result B (h.socket b e) v.1.2 ∧ v.2 ≤ F.coefficient

def WorksNear (F : Device W E₀) (ask : Shelf.Get W) (c : ℕ) (reader : E₀ → Digit) (p r : ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
    {L : Library} {P : Tour.Points}, Base h L P → ∀ w,
      NearAccurate F ask c reader p r h L P w

end GMP.Panels.Thick

