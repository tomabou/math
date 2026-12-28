import GMP.Panels.Schedule.LocalPlans
import GMP.Panels.Delta
import GMP.Mutual.Bilateral
import GMP.Correction.Axis
import GMP.Rays.History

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

/-!
# The operations used by an interval with corrected coordinates

The static and daily arrays are separate. A call may lend either array to a
lookup and receives the same array back. The chronological pivot tape and
the path ledger are needed only on the day of preparation. The current
tour is needed for preparation and exact table entries.
-/

abbrev Query := Bool × Axis.Face
abbrev Four := Couple × Couple

def request (b : Bool) (e : h.Badge) (u : Plugs.Units) : Query := (b,e.row.val,u)

structure Allowed (B : h.Bag) (b : Bool) (e : h.Badge) (u : Plugs.Units) : Prop where
  live : B.sense true e.row
  shape : b = false → 0 < h.rank e.row
  shows : h.Shows u (h.stencil (h.socket b e))

structure Result (B : h.Bag) (c : h.Terminal) (z : Four) : Prop where
  old : B.Carries z.1 (Refresh.mix B.U (h.stencil c) 0)
  fresh : ∃ o X, B.SparseVersion c o X ∧ B.Carries z.2 X

structure Base (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points) : Prop where
  size : Budget.Shape n m k
  lineage : Change.Lineage G.matrix s t h.code
  lib : Valid h L
  first : ∃ rot, Tour.Realizes G (Refresh.onTree s h.roots) rot (Tour.rankAt P)

def price (coefficient exponent n : ℕ) := coefficient * (Time.width n + 1)^exponent

abbrev Kit (W D : Type) := Plugs.Source W × D
abbrev ShelfDay (W D Y : Type) := Kit W D × Y
abbrev Today (W D E : Type) := Kit W D × Delta.Room W × Axis.Tape × ℕ × E

/-- Only finite arrays and explicit scalar values pass through the four
routines. The two predicates refer to an abstract state solely in proofs. -/
structure Device (W E : Type) where
  D : Type
  Y : Type
  init : Routine Bit (Plugs.Source W × ℕ) (Kit W D)
  prepare : Routine Bit (Today W D E) (Today W D E × Y)
  coordinates : Routine Bit (ShelfDay W D Y × Query) (ShelfDay W D Y × Four)
  entry : Routine Bit ((ShelfDay W D Y × E) × Axis.Face × Axis.Face)
    ((ShelfDay W D Y × E) × Bit)
  Known : ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}, FrozenChart G s t k a → D → Prop
  Good : ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a},
    h.Bag → (ℕ → ℕ) → Y → Prop
  coefficient : ℕ
  exponent : ℕ

def Device.cost (F : Device W E₀) (n : ℕ) := price F.coefficient F.exponent n

structure Accurate (F : Device W E₀) (ask : Shelf.Get W) (c : ℕ)
    (reader : E₀ → Digit) (p r : ℕ)
    (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points) (w : W) : Prop where
  init : ∃ d, (F.init.run (h.stems L a.rows P w,k)).1 = (h.stems L a.rows P w,d) ∧
    F.Known h d ∧ (F.init.run (h.stems L a.rows P w,k)).2 ≤ F.cost n * m
  prepare : ∀ {B : h.Bag} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
      {d : F.D} {a₀ : Axis.Tape} {q : Delta.Room W} {e : E₀} {rot rank : ℕ → ℕ},
    F.Known h d → T.Travels true B ℓ → T.Recorded B.days a₀ →
    Delta.State B true ask c q →
    Tour.Realizes G B.activeAt rot rank →
    Tour.ReadsRank (Tour.room n m) (price p r n) (reader e) rank →
    let z : Today W F.D E₀ := ((h.stems L a.rows P w,d),q,a₀,B.days,e)
    ∃ y, (F.prepare.run z).1 = (z,y) ∧ F.Good B rank y ∧
      (F.prepare.run z).2 ≤ F.cost n * (B.days * (k+1) + 1)
  coordinates : ∀ {B : h.Bag} {d : F.D} {y : F.Y} {rank : ℕ → ℕ}
      {b : Bool} {e : h.Badge} {u : Plugs.Units},
    F.Known h d → F.Good B rank y → Allowed B b e u →
    let z : ShelfDay W F.D F.Y := ((h.stems L a.rows P w,d),y)
    let v := F.coordinates.run (z,request b e u)
    v.1.1 = z ∧ Result B (h.socket b e) v.1.2 ∧ v.2 ≤ F.cost n
  entry : ∀ {B : h.Bag} {d : F.D} {y : F.Y} {e₀ : E₀} {rot rank : ℕ → ℕ}
      {e f : h.Badge} {u v : Plugs.Units},
    F.Known h d → F.Good B rank y →
    Tour.Realizes G B.activeAt rot rank →
    Tour.ReadsRank (Tour.room n m) (price p r n) (reader e₀) rank →
    Allowed B false e u → Allowed B true f v → h.rank e.row = h.rank f.row+1 →
    let z : ShelfDay W F.D F.Y × E₀ := (((h.stems L a.rows P w,d),y),e₀)
    let out := F.entry.run (z,(e.row.val,u),(f.row.val,v))
    out.1 = (z,B.table (h.upperPort e) (h.lowerPort f)) ∧ out.2 ≤ F.cost n

def Works (F : Device W E₀) (ask : Shelf.Get W) (c : ℕ) (reader : E₀ → Digit) (p r : ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
    {L : Library} {P : Tour.Points}, Base h L P → ∀ w,
      Accurate F ask c reader p r h L P w
end GMP.Panels.Thick

