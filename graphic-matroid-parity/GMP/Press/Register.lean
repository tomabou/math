import GMP.Press.Send

/-! # The register before, during, and after writing one date -/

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

def cabinet (E₀ : h.Printer) (O : Press.Kit W) (ε : Bool) (ask : Shelf.Get W)
    (c : ℕ) (B : h.Bag) (T : h.Itinerary) (v : Press.Cabinet W) :=
  v.1 = O ∧ E₀.Trace T (B.days*(k+1)) v.2.1 ∧ Delta.State B ε ask c v.2.2

def online (E₀ : h.Printer) (O : Press.Kit W) (ε : Bool) (ask : Shelf.Get W)
    (c : ℕ) (B : h.Bag) (T : h.Itinerary) (v : Press.Roll W) :=
  Thresholds.Listed n (k+1) B.days (E₀.pages T) v.1 ∧ E₀.cabinet O ε ask c B T v.2

def writing (E₀ : h.Printer) (O : Press.Kit W) (ε : Bool) (ask : Shelf.Get W)
    (c : ℕ) (B : h.Bag) (T : h.Itinerary) (Z : Positions (Row n m)) (i : ℕ)
    (v : Press.Roll W) :=
  v.2.1 = O ∧ E₀.InPrint T (B.days*(k+1)+i) v.1 v.2.2.1 ∧
    Delta.Pending B ε ask c Z i v.2.2.2

theorem online.start (now : E₀.online O ε ask c B T roll)
    (Y : (B.view ε).Day Z) :
    E₀.writing O ε ask c B (T.arrive B.days Z (B.next Y)) Z 0 roll :=
  ⟨now.2.1,beginning now.2.2.1 now.1,Delta.pending_zero.mpr now.2.2.2⟩

structure Installed (E₀ : h.Printer) (O : Press.Kit W) (ask : Shelf.Get W) (fee : ℕ) : Prop where
  read : ∃ l r, E₀.Produces ask O l ∧ (∀ x, (Press.sheetCode.run x).2 ≤ r) ∧ fee = 4*l+r+18
  size : O.1.1.1.1 = n

def multiple (B : h.Bag) (ε : Bool) := 2*(if ε then B.days else 0)+1

def changes (B : h.Bag) (ε : Bool) (c : ℕ) :=
  Delta.fee c * multiple B ε * (2*k+1) * Time.width n

end Printer
end GMP.Panels.FrozenChart
