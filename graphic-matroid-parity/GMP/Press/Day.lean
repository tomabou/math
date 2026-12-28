import GMP.Press.Calendar
import GMP.Panels.Schedule.Budget
import GMP.Refresh.Board

/-! # Existence of an advanced ledger on every legal update -/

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

variable {a₀ b₀ q : ℕ} {L' : Library} {u : Plugs.Source W} {O : Press.Kit W}
  {E₀ : h.Printer} {books : Thresholds.Book} {out : Axis.Tape}
  {bits : Array Bool} {book : Commit.Book}
namespace Printer
variable {h}
variable {a₁' : ℕ} {ask : Shelf.Get W}
  {cab : Press.Cabinet W} {roll : Press.Roll W} {Y : (B.view ε).Day Z}
variable {cap fee : ℕ} {ids : Array ℕ} {data : Tour.History.Data}

structure Daybook (E₀ : h.Printer) (O : Press.Kit W) (ε : Bool)
    (ask : Shelf.Get W) (c cap : ℕ) (B : h.Bag) (T : h.Itinerary) (ℓ : Tracks.Ledger G) :
    Prop where
  flight : T.Travels ε B ℓ
  saved : ∃ roll, E₀.online O ε ask c B T roll
  resident : ∃ D, ℓ.Present (Press.wall k cap ε) (Tracks.span n) D
  limit : B.days ≤ cap

namespace Daybook
variable (booked : E₀.Daybook O ε ask c cap B T ℓ)

include booked

theorem current : ℓ.tree ℓ.time = B.activeAt := by
  rw [booked.flight.tree _ le_rfl,booked.flight.stop]

theorem limit_date : ℓ.time < cap+1 := Nat.lt_succ_iff.mpr (booked.flight.time.trans_le booked.limit)

variable (sh : Budget.Shape n m k) (allowance : cap*(2*k+1) ≤ n)
  (used : B.days < cap)

include sh allowance used in
theorem born (Y : (B.view ε).Day Z)
    (ok : E₀.online O ε ask c (B.next Y) (T.arrive B.days Z (B.next Y)) roll)
    (ed : Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt ids)
    (bound : ids.size ≤ 4*multiple B ε*(2*k+1)) :
    ∃ ℓ', E₀.Daybook O ε ask c cap (B.next Y)
      (T.arrive B.days Z (B.next Y)) ℓ' ∧ ℓ.Following ℓ' := by
  obtain ⟨D,seen⟩ := booked.resident
  have le : cap ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans allowance
  have time : ℓ.time + 1 ≤ n+1 := booked.limit_date.trans_le (Nat.succ_le_succ le)
  rw [← booked.current] at ed
  obtain ⟨⟨x,step,act,snap,_⟩,_⟩ := Tracks.commit_spec seen (B.next Y).spanning ed
    (Press.edit_room (Press.edit_fit used bound))
    (Press.wall_fit sh.vertices sh.length_le allowance time)
  refine ⟨x,⟨?_,⟨_,ok⟩,⟨_,snap⟩,used⟩,ids,step⟩
  rw [← booked.flight.time]
  exact booked.flight.after Y ⟨ids,step⟩ act

end Daybook
end Printer
end GMP.Panels.FrozenChart
