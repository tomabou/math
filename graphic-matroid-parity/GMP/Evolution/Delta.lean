import GMP.Evolution.Plan
import GMP.Panels.Delta

namespace GMP.Records

def transport (n k c : ℕ) := Panels.Delta.fee c * (2*k+1) * Time.width n

end GMP.Records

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

namespace Study

variable {h} {cpu : Records.Machine (Delta.Room W)} (F : h.Study cpu)
  {ask : Shelf.Get W}

def delta (prep : F.prepared = fun B => Delta.State B false ask c) :
    F.Motion (Delta.send ask) (Records.transport n k c) where
  partialAt B := Delta.Pending B false ask c
  init := by
    intro B Z q eq
    rw [prep] at eq
    exact Delta.pending_zero.mpr eq
  edit := by
    intro B Z Y paired i lt q prior bits
    have e := Delta.sent Y paired lt prior bits
    dsimp only
    split
    next yes => rw [ite_eq_left yes] at e; exact e
    next no =>
      rw [ite_eq_right no] at e
      obtain ⟨ok,set,ed,small,cost⟩ := e
      refine ⟨ok,prep ▸ set,ed,?_,?_⟩
      · simp only [Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.zero_add,mul_one] at small
        omega
      simpa only [Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.zero_add,mul_one,
        Records.transport] using cost

end Study
end GMP.Panels.FrozenChart
