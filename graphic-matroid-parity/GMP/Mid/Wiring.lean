import GMP.Mid.Certified
import GMP.Press.Commit
import GMP.Press.Credit
import GMP.Evolution.Delta

/-! # Wiring the printer to the current search -/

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

variable {cpu : Records.TwoName (Press.Cabinet W)}
  {desk : Records.Desk (Press.Roll W)}
  {ask : Shelf.Get W} {O : Press.Kit W} {fee cap : ℕ} {roll : Press.Roll W}
  {bits : Array Bool}

namespace Edition
variable {h} (F : h.Edition cpu (cap+1))

structure Wired (O : Press.Kit W) (ask : Shelf.Get W) (c fee : ℕ) : Prop where
  shape : Budget.Shape n m k
  bound : cap*(2*k+1) ≤ n
  makes : F.printer.Installed O ask fee
  base : F.prepared = F.printer.cabinet O false ask c
  extra : ∀ B, F.extra B = Press.advance (cap-B.days) k fee

def deck (F : h.Edition cpu (cap+1)) (O : Press.Kit W) (ask : Shelf.Get W)
    (c : ℕ) (B : h.Bag) (T : h.Itinerary) (ℓ : Tracks.Ledger G) :=
  F.printer.Daybook O false ask c cap B T ℓ

noncomputable def tomorrow (T : h.Itinerary) (Y : (B.view false).Day Z) :=
  T.arrive B.days Z (B.next Y)

namespace Wired

variable {F} (line : F.Wired O ask c fee)

include line in
theorem read :
    F.ready B T roll ↔ F.printer.online O false ask c B T roll := by
  rw [ready,line.base]
  rfl

include line in
theorem after (now : F.deck O ask c B T ℓ) (free : B.days < cap)
    (Y : (B.view false).Day Z) (paired : Corridor.Paired (k+1) Z) :
    ∃ ℓ', F.deck O ask c (B.next Y) (tomorrow T Y) ℓ' ∧ ℓ.Following ℓ' :=
  Printer.Daybook.after now line.makes Y paired line.shape line.bound free

def waiting (F : h.Edition cpu (cap+1)) (O : Press.Kit W) (ask : Shelf.Get W) (c : ℕ)
    (T : h.Itinerary) (ℓ : Tracks.Ledger G) (Y : (B.view false).Day Z) (i : ℕ)
    (env : Records.Desk (Press.Roll W)) :=
  ∃ r ids data, F.printer.writing O false ask c B (tomorrow T Y) Z i r ∧
    ℓ.Present (Tracks.wall (2*k+1)) (Tracks.span n) data ∧
    env = Thresholds.status n m k (cap+1) ℓ.time (r,Bag.cells h F.store F.rows) ids data

include line in
theorem started (Y : (B.view false).Day Z) (ok : (F.date B T ℓ).site.config desk) :
    waiting F O ask c T ℓ Y 0 desk := by
  obtain ⟨⟨q,z⟩,ids,D,⟨yes,eq⟩,present,rfl⟩ := ok
  change z = Bag.cells h F.store F.rows at eq
  subst z
  exact ⟨q,ids,D,(line.read.mp yes).start Y,present,rfl⟩

end Wired
end Edition
end GMP.Panels.FrozenChart
