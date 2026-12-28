import GMP.Press.Ready

/-! # Matching the rows named on a descent -/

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

theorem Produces.sectionAt (maker : E₀.Produces get O c)
    (Z : Positions (Row n m)) (d : ℕ) (book : Commit.Book) :
    let run := Press.column get (O,descriptor book Z d)
    run.1 = (O,E₀.printCell Z d) ∧ run.2 ≤ 4*c+6 := by
  have a := Press.duo_spec (maker false (Z (d+1)).1) (maker false (Z (d+1)).2)
  have b := Press.duo_spec (maker true (Z d).1) (maker true (Z d).2)
  have eq := Press.column_spec (g := descriptor book Z d) a b
  exact ⟨eq.1,eq.2.trans (by omega)⟩

theorem printed (E₀ : h.Printer) (T : h.Itinerary) (j d : ℕ) :
    Press.sheet ((n,d),E₀.printCell (T.rows j) d) = E₀.pages T j d := rfl

end Printer
end GMP.Panels.FrozenChart
