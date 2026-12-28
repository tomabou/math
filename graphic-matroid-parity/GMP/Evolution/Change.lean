import GMP.Evolution.Positions
import GMP.Inspect.Date

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Tour GMP.Tour.History

variable {n m Q bits t u i z : ℕ}
  {G : Instance (Fin n) (Fin m)} {a b : Ledger G}
  {D : Data} {ids : Array ℕ} {r s : Times}
  {after : ℕ → Bool} {rot : ℕ → ℕ}

namespace Ledger

def Following (a b : Ledger G) := ∃ u, a.Goes b u

namespace Following
variable (ok : a.Following b)
include ok

theorem aligned (ed : Edits (2*m+n) (a.tree a.time) (b.tree b.time) ids) :
    a.Goes b ids := by
  obtain ⟨_,x⟩ := ok
  exact ⟨x.time,x.rot,x.tree,x.pos,ed⟩

theorem time : b.time = a.time + 1 := by
  obtain ⟨_,x⟩ := ok
  exact x.time

theorem step (prior : a.Present Q bits D)
    (ed : Edits (2*m+n) (a.tree a.time) (b.tree b.time) ids)
    (few : 2*ids.size+1 ≤ Q) (fit : b.time*Q ≤ 2^bits) :
    let z := commit (D,ids)
    b.Present Q bits z.1.2 ∧ z.1.1 = ids ∧
      z.2 + bank Q bits b.time ≤ pay Q bits ids.size + bank Q bits a.time := by
  have fee : (a.time+1)*Q ≤ 2^bits := by rw [← ok.time]; exact fit
  obtain ⟨⟨x,now,tree,good,eq⟩,cost⟩ :=
    commit_spec prior (b.real _ le_rfl).tree ed few fee
  rw [← ok.time] at cost
  exact ⟨same_date (ok.aligned ed) now tree.symm good,eq,cost⟩

end Following

end Ledger

end GMP.Queries.Tracks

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
namespace Bag

variable {h} (B : h.Bag)

theorem within_dates : B.days < Tracks.dates n (2*k+1) := by
  have total := (card_le_univ _).trans' (B.exchange.rows.ge)
  have lim : B.days * (2*k+1+1) ≤ n := by
    apply le_trans _ h.initial.2.le
    simpa [UMP.Dictionary.Index,Nat.mul_comm] using total
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < 2*k+1)).mpr
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) lim))

end Bag
end GMP.Panels.FrozenChart
