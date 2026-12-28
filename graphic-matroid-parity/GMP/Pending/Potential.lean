import GMP.Pending.Pair

/-!
# A strictly decreasing count for repairs
-/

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

variable {J K : h.Peak} {p : h.Loose}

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

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

def freshRows (n m : ℕ) (a : Posts.ArrayOf Tracks.Badge) :=
  (Finset.univ : Finset (Row n m)).filter fun i =>
    (Classes.table Tracks.blank a i.val).2.1.1 % 2 = 0

def freshCount (n m : ℕ) (a : Posts.ArrayOf Tracks.Badge) := (freshRows n m a).card

theorem fresh_le (n m : ℕ) (a : Posts.ArrayOf Tracks.Badge) :
    freshCount n m a ≤ numRows n m := by
  apply le_trans (Finset.card_le_univ _)
  exact le_of_eq (Fintype.card_fin (numRows n m))

theorem mem_fresh (r : Row n m) :
    r ∈ freshRows n m array ↔ (Classes.table Tracks.blank array r.val).2.1.1 % 2 = 0 :=
  by simp [freshRows]

theorem spent {p : Pattern} (ne : p ≠ .base) (valid : r.val < array.size) :
    r ∉ freshRows n m (array.setIfInBounds r.val (h.pairAt S r p)) := by
  rw [mem_fresh,Classes.table,Array.getElem?_setIfInBounds_self,ite_eq_left valid,
    Option.getD_some,h.unwritten_iff]
  exact ne

theorem less_fresh {p : Pattern} (ne : p ≠ .base) (valid : r.val < array.size)
    (init : Classes.table Tracks.blank array r.val = h.pairAt S r .base) :
    freshCount n m (array.setIfInBounds r.val (h.pairAt S r p)) < freshCount n m array := by
  have out := h.spent (S := S) ne valid
  have prior : r ∈ freshRows n m array := by
    rw [mem_fresh,init,h.unwritten_iff]
  apply Finset.card_lt_card
  constructor
  · intro w hw
    have d : r.val ≠ w.val := fun eq => out (Fin.ext eq ▸ hw)
    rw [mem_fresh,Classes.table,Array.getElem?_setIfInBounds,ite_eq_right d] at hw
    exact (mem_fresh _).mpr hw
  exact fun sub => out (sub prior)

end GMP.Panels.FrozenChart
