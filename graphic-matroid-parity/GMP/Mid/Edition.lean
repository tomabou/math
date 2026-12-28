import GMP.Mid.Card

/-! # Dates and the unchanged registration -/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}


open GMP.Queries.Channels
open GMP.Queries.Anchor (Cuts)
variable {Z : Commit.Positions (Row n m)} {B' : h.Bag} {ℓ ℓ' : Tracks.Ledger G}

open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Thresholds (Journal)
variable {T T' : h.Itinerary} {lane limit : ℕ} {N : ℕ} {d₀ : Fin (k+1)}
  {j₀ : Fin 2}

variable {aux : Type} {env : Records.Desk aux} {slot : Tracks.Badge}
  {array : Posts.ArrayOf Tracks.Badge} {ids : Array ℕ} {data : Tour.History.Data}
  {sel : ℕ} {ban : Classes.Ban} {p : ℕ} {tab : Classes.Table Tracks.Badge}
open GMP.Queries.Thresholds (Batch Date)

variable {cpu : Records.TwoName aux}
  {send : Records.Editor (Thresholds.Book × aux)}
  {step : Posts.Step cpu.engine.sys}


structure Edition {aux : Type} (cpu : Records.TwoName aux) (p : ℕ) where
  prepared : h.Bag → h.Itinerary → aux → Prop
  extra : h.Bag → ℕ
  printer : h.Printer
  positive : 0 < k
  sizes : Bounds.Input n m (2*k+1) p
  library : Library
  lib : Valid h library
  store : Plugs.Store
  stored : Materialized (k,library,h.pack.1.1) store
  rows : Array Tree.Row
  base : Tree.Chart G s rows


variable {desk : Records.Desk (Thresholds.Book × aux)}
namespace Edition
variable {h} (F : h.Edition cpu p) 

noncomputable def batch :
    Thresholds.Batch (cpu.fee.bus _) (Records.header_ok aux) cpu.engine.sys G k p where
  sizes := F.sizes
  level := h.rank
  charge := cpu.fee.rate (Time.width n)
  complete := (cpu.engine.correct G F.sizes).some

def listed (B : h.Bag) (T : h.Itinerary) (K : Thresholds.Book) :=
  Thresholds.Listed n (k+1) B.days (F.printer.pages T) K

def ready (B : h.Bag) (T : h.Itinerary) (q : Thresholds.Book × aux) :=
  F.listed B T q.1 ∧ F.prepared B T q.2

noncomputable def date (B : h.Bag) (T : h.Itinerary) (ℓ : Tracks.Ledger G) :
    Thresholds.Date F.batch where
  history := ℓ
  pages := F.printer.pages T
  base := (B.view false).initial
  extra := F.extra B
  labels := h.Printed F.store
  files := fun y => F.ready B T y.1 ∧ y.2 = Bag.cells h F.store F.rows
  admit := fun _ h => h.range F.positive F.lib F.stored p B false

theorem balance : F.batch.plan.hunt + cpu.fee.rate (Time.width n) + 80 ≤ F.batch.plan.price :=
  F.batch.local_pay

theorem contents (inDate : (F.date B T ℓ).site.config desk) :
    Records.tables (Records.strip desk) = Bag.cells h F.store F.rows ∧
    Tour.ReadsRank (Tour.room n m) (Records.Fees.visit (Time.width n))
      (Records.index (Records.strip desk)) (ℓ.pos ℓ.time) := by
  obtain ⟨y,ids,D,files,snap,rfl⟩ := inDate
  exact ⟨files.2,Tour.History.Snapshot.current_spec snap⟩

end Edition
end GMP.Panels.FrozenChart
