import GMP.Vault.Follows
import GMP.Press.Commit
import GMP.Press.Origin

/-! # The data used throughout a batch with corrected coordinates -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names UMP.HI
open GMP.Trail GMP.Shell.Meta GMP.Cost GMP.Queries GMP.Plugs Commit
open GMP.Tour.History (Data)
open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Channels
open scoped Classical Matrix

variable {n m k c i j d lane limit cap amount fee : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a}
  {W : Type} {F : Thick.Device W Data} {ask : Shelf.Get W}
  {B A : h.Bag} {T : h.Itinerary} {ℓ ℓ' : Tracks.Ledger G}
  {Z : Positions (Row n m)} {front : Front (Row n m)}
  {r w r₃ : Row n m} {e f : h.Badge}
  {sel : ℕ} {ban : Classes.Ban} {slot : Tracks.Badge}
  {tab : Classes.Table Tracks.Badge} {array : Posts.ArrayOf Tracks.Badge}
  {b : Bool} {N : ℕ} {β : Fin 2} {v : Plugs.Units}
  {L : Library} {S : Plugs.Store} {P : Tour.Points} {w₀ : W} {data : Data}
  {roll : Press.Roll W} {ids : Array ℕ} {bits : Array Bool}

attribute [local irreducible] pack

def rankBudget : ℕ := 20000

theorem rank_budget (n : ℕ) :
    Tour.History.travelCost (Tracks.span n)+3 ≤ Thick.price rankBudget 2 n := by
  unfold Tour.History.travelCost Tracks.span Bounds.bits Thick.price rankBudget
  ring_nf
  omega

theorem on_rank {Q : ℕ} (present : ℓ.Present Q (Tracks.span n) data) :
    Tour.ReadsRank (Tour.room n m) (Thick.price rankBudget 2 n)
      (Tour.History.current data) (ℓ.pos ℓ.time) :=
  ⟨(Tour.History.Snapshot.current_spec present).value,
    fun x hx => ((Tour.History.Snapshot.current_spec present).price x hx).trans (rank_budget n)⟩

structure Station (h : FrozenChart G s t k a) (F : Thick.Device W Data)
    (ask : Shelf.Get W) (c cap : ℕ) where
  library : Library
  lib : Valid h library
  store : Plugs.Store
  stored : Materialized (k,library,h.pack.1.1) store
  point : Tour.Points
  words : W
  copy : Library
  base : Thick.Base h copy point
  static : F.D
  known : F.Known h static
  total : Thick.Total F F.cost
  exactAt : Thick.Accurate F ask c Tour.History.current rankBudget 2 h copy point words
  printer : h.Printer
  kit : Press.Kit W
  fee : ℕ
  makes : printer.Installed kit ask fee
  capacity : cap*(2*k+1) ≤ n
  positive : 0 < k

structure Dated (h : FrozenChart G s t k a) (F : Thick.Device W Data) where
  route : h.Itinerary
  ledger : Tracks.Ledger G
  roll : Press.Roll W
  archive : Vault.ShelfOf F.Y
  data : Data

namespace Station
variable (M : h.Station F ask c cap) (y : h.Dated F)

def box : Thick.Kit W F.D := (h.stems M.copy a.rows M.point M.words,M.static)
def bundle : Vault.Bundle F := (M.box,y.archive)
def files : Vault.State F := ((y.roll,M.bundle y),Bag.cells h M.store a.rows)
def day : Depth.Calendar G := Vault.calendar (M.files y) y.ledger (M.printer.pages y.route)

end Station
end GMP.Panels.FrozenChart
