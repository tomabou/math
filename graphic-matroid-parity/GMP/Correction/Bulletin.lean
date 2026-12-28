import GMP.Correction.Axis
import GMP.Correction.Contact
import GMP.Thresholds.Reply

/-! # Physical records and the resident upper thresholds -/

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


/-- The fixed program used to compute the two labels of a real address.
The equations below only refer to its result. -/
structure Printer (h : FrozenChart G s t k a) where
  print : Bool → Row n m → Plugs.Units
  shown : ∀ b r, h.allocatedRow r → (b = false → 0 < h.rank r) →
    h.Shows (print b r) (h.stencil (h.socket b (h.realToken r)))

namespace Printer
variable {h} (E₀ : h.Printer)

def face (b : Bool) (r : Row n m) : Axis.Face := (r.val,E₀.print b r)

def pair (b : Bool) (r : Row n m × Row n m) : Axis.Pair :=
  (E₀.face b r.1,E₀.face b r.2)

def printCell (Z : Positions (Row n m)) (d : ℕ) : Axis.Cell :=
  (E₀.pair false (Z (d+1)),E₀.pair true (Z d))

theorem side (b : Bool) (Z : Positions (Row n m)) (i : ℕ) (c : Fin 2) :
    Axis.atSide (E₀.pair b (Z i)) c = E₀.face b (rowOf Z c i) := by
  unfold rowOf Axis.atSide pair
  split <;> rfl

theorem document (Y : (B.view ε).Day Z) (bound : d < k+1) :
    h.Documented Z d (E₀.printCell Z d) := by
  unfold printCell
  constructor
  · intro c
    rw [E₀.side]
    obtain ⟨on,lev⟩ := Y.row c (i := d+1) bound
    exact ⟨rfl,E₀.shown _ _ (B.known on) (fun _ => lev.symm ▸ Nat.succ_pos _)⟩
  intro c
  rw [E₀.side]
  exact ⟨rfl,E₀.shown _ _ (B.known (Y.row c (i := d) bound.le).1) (by simp)⟩

def codes (d : ℕ) (r : Row n m) : Tracks.Pairs :=
  Cords.leaves (n,Cords.sign (decide ((d+1)%2 = 0),E₀.print false r))

def pages (T : h.Itinerary) : Journal :=
  fun j d => (E₀.codes d (T.rows j (d+1)).1,E₀.codes d (T.rows j (d+1)).2)

theorem saved (T : h.Itinerary) (t : ℕ) (Z : Positions (Row n m)) (B : h.Bag) :
    Thresholds.Follows (k+1) t (E₀.pages T) (E₀.pages (T.arrive t Z B)) := by
  intro i hi j _
  simp only [pages,Itinerary.arrive,ite_eq_left hi]
  rfl

theorem mem {q : ℕ} (β : Fin 2)
    (hit : q ∈ Anchor.tokens 2 (E₀.codes d (rowOf (T.rows j) β (d+1)))) :
    q ∈ Anchor.tokens 3 (E₀.pages T j d) := by
  change q ∈ Anchor.tokens 2 (E₀.codes d (T.rows j (d+1)).1) ++
    Anchor.tokens 2 (E₀.codes d (T.rows j (d+1)).2)
  apply List.mem_append.mpr
  rw [rowOf] at hit
  split at hit
  · exact .inl hit
  exact .inr hit

end Printer
end GMP.Panels.FrozenChart
