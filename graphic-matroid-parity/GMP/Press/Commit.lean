import GMP.Press.Ongoing

/-! # Committing the edited tour pays for one more date -/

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

namespace Daybook
variable (booked : E₀.Daybook O ε ask c cap B T ℓ)

variable (maker : E₀.Installed O ask fee) (Y : (B.view ε).Day Z)
  (paired : Corridor.Paired (k+1) Z)


include booked in
theorem commit (sh : Budget.Shape n m k) (allowance : cap*(2*k+1) ≤ n)
    (used : B.days < cap) (step : ℓ.Following ℓ')
    (future : E₀.Daybook O ε ask c cap (B.next Y) T' ℓ')
    (seen : ℓ.Present (Press.wall k cap ε) (Tracks.span n) data)
    (ed : Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt ids)
    (bound : ids.size ≤ 4*multiple B ε*(2*k+1)) :
    let Q := Press.wall k cap ε
    let run := Tracks.commit (data,ids)
    ℓ.Goes ℓ' ids ∧ ℓ'.Present Q (Tracks.span n) run.1.2 ∧ run.1.1 = ids ∧
      run.2 + Tracks.bank Q (Tracks.span n) ℓ'.time ≤
        Press.width k cap ε * Tracks.cost (Time.width n) + Tracks.bank Q (Tracks.span n) ℓ.time := by
  rw [← booked.current,← future.current] at ed
  have le : cap ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans allowance
  have date := future.limit_date.le.trans (Nat.succ_le_succ le)
  have small := Press.edit_fit used bound
  obtain ⟨snap,eq,pay⟩ := step.step seen ed (Press.edit_room small)
    (Press.wall_fit sh.vertices sh.length_le allowance date)
  have hi := Tracks.pay_bounds (Press.positive used ε k) small (Time.width n)
  exact ⟨step.aligned ed,snap,eq,pay.trans (Nat.add_le_add_right hi _)⟩

end Daybook
end Printer
end GMP.Panels.FrozenChart
