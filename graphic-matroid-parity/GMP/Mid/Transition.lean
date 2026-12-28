import GMP.Mid.Pay
import GMP.Queries.Posts.Shift

/-! # Completing a transition, including the comparisons for every opening -/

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

namespace Wired
variable {F} (line : F.Wired O ask c fee) (booked : F.deck O ask c B T ℓ)
  (free : B.days < cap) (Y : (B.view false).Day Z) (paired : Corridor.Paired (k+1) Z)
  (future : F.deck O ask c (B.next Y) (tomorrow T Y) ℓ')
  (step : ℓ.Following ℓ') (lo : ((B.next Y).view false).initial.Refines D₁)

attribute [local irreducible] Records.writer Press.send Tracks.commit

noncomputable def transition (bits : Array Bool) :
    Posts.Transition (F.date B T ℓ).site (F.date (B.next Y) (tomorrow T Y) ℓ').site D₁
      (Records.writer (Press.send ask)) (h.book bits) Z (k+1)
      (Records.expense n k (Records.transport n k c)) where
  positive := Nat.succ_pos _
  bound := future.limit_date.trans_le (Nat.le_pow_clog (by decide : 1 < 2) (cap+1))
  survive := lo
  persisted := fun _ ok => ok
  pendingAt := waiting F O ask c T ℓ Y
  before := fun _ => line.started Y
  bank := bank F fee T Y ℓ ℓ'
  deposit := Press.pay_start _ _ _ _
  transfer := Press.pay_end _ _ _ _
  cost := Records.feeAt n k (Records.transport n k c)
  amount := (Records.expense_eq n k (Records.transport n k c)).le
  send := fun _ lt _ old => line.update booked free Y paired future step lo lt old bits

include line booked free paired future step lo in
theorem moves (bits : Array Bool) :
    let C := (F.date B T ℓ).site.catalog (cpu.driver (Press.send ask))
    let C' := (F.date (B.next Y) (tomorrow T Y) ℓ').site.catalog (cpu.driver (Press.send ask))
    Nonempty (Commit.Moves C C' D₁ (h.book bits) Z (k+1)
      (Records.expense n k (Records.transport n k c))) :=
  (line.transition booked free Y paired future step lo bits).moves rfl

end Wired
end Edition
end GMP.Panels.FrozenChart
