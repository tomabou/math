import GMP.Epoch.Erase
import GMP.Epoch.Load
import GMP.Panels.Thick.Near
import GMP.Third.Good

/-! # Constant data for a batch and the page for one date -/

namespace GMP.Epoch

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Direct GMP.Near.Fixed 
open GMP.Hues.Private (Desk)
open GMP.Tour.History (Data)
open GMP.Console (Focus)

variable {F : Thick.Device W Data} {B : h.Bag} {u v₁ : Front (Row n m)}
  {r y i : Row n m} {sel : ℕ} {ban : Classes.Ban}
  {q : Near.Atlas.Store} {P : Tour.Points} {M : Near.Markers.Table}
  {T : h.Itinerary} {ℓ : Tracks.Ledger G} {out : Axis.Tape} {cap : ℕ}
  {f : Bool} {g : Row n m → Bool}
variable {p p' : Page F} {g' : Row n m → Bool} {e : Space F}
open GMP.Near.Engine (Prompt Batch)
open GMP.Near.Pure (Values)
open GMP.Panels.Dispatch (Request)
variable {α : Duo (Space F)} {st : α.Active} {x₁ x₂ : Batch 4} {o : Stock α x₁ x₂}
  {H : Near.Short.Menu × Near.Short.Menu} {vals : Values} {q₁ : Near.Tier.Request}

structure Place (h : FrozenChart G s t k a) (F : Thick.Device W Data)
    (ask : Shelf.Get W) (c cap : ℕ) where
  library : Trail.Library
  store : Plugs.Store
  stored : Plugs.Materialized (k,library,h.pack.1.1) store
  point : Tour.Points
  contact : Near.Contact.Base
  cluster : Cluster.Store
  markers : Near.Markers.Table
  roots : ℕ → Node n m
  prepared : Boundary.Prepared h roots library markers
  copy : Trail.Library
  words : W
  base : Thick.Base h copy point
  static : F.D
  known : F.Known h static
  accurate : Thick.NearAccurate F ask c Tour.History.current rankBudget 2 h copy point words
  printer : h.Printer
  kit : Press.Kit W
  fee : ℕ
  makes : printer.Installed kit ask fee
  capacity : cap*(2*k+1) ≤ n
  positive : 0 < k

structure Sheet (h : FrozenChart G s t k a) (F : Thick.Device W Data) where
  route : h.Itinerary
  ledger : Tracks.Ledger G
  roll : Press.Roll W
  coord : F.Y
  quick : Tour.Quick.State
  atlas : Near.Atlas.Store

namespace Place

variable (b : Place h F ask c cap) (l : Sheet h F)

def tools : Near.Registry.Tools := (b.markers,h.charts.2)
def box : Thick.Kit W F.D := (h.stems b.copy a.rows b.point b.words,b.static)
def today : Thick.ShelfDay W F.D F.Y := (b.box,l.coord)
def nodes : Nodes := (h.thinOrigin b.point,b.contact,b.cluster)

def page : Page F :=
  ⟨l.atlas,b.nodes,((Tree.capacity n m,k,l.ledger.time),b.tools,b.store),
    b.today l,l.quick,l.roll⟩

structure Good (b : Place h F ask c cap) (B : h.Bag) (l : Sheet h F) : Prop where
  flight : l.route.Travels true B l.ledger
  localAt : b.printer.online b.kit true ask c B l.route l.roll
  seen : l.ledger.Present (Press.wall k cap true) (Tracks.span n) l.quick.1
  limit : B.days ≤ cap
  primed : EntryList.Primed h b.markers b.point l.roll.2.2.1 l.ledger.time l.atlas
  coord : F.Good B (l.ledger.pos l.ledger.time) l.coord
  rank : ∃ r, Tour.ReadsRank (Tour.room n m) r (Tour.Quick.rank l.quick) (l.ledger.pos l.ledger.time)

end Place

def Sheet.menu (l : Sheet h F) (x : Batch 4) :=
  Near.Atlas.menu k x.s l.ledger.time l.atlas

def menus (l : Sheet h F) (x₁ x₂ : Batch 4) := (l.menu x₁,l.menu x₂)

def Guard (B : h.Bag) (g : Row n m → Bool) := ∀ z, g z = true → B.sense true z

end GMP.Epoch
