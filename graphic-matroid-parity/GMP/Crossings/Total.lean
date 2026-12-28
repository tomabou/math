import GMP.Crossings.Read
import GMP.Queries.Channels.Column

/-!
# Summing the two auxiliary tests

For any cut, each station token is counted an even number of
times. This identity works also when some terminals coincide.
-/

namespace GMP.Records

open GMP.Queries GMP.Cords
open GMP.Queries.Tracks (Pairs)
open GMP.Queries.Channels (contacts contacts_left)
open GMP.Queries.Anchor (tokens)
open GMP.Four (Quad Pattern)

variable {i j n m : ℕ} {p : Pairs} {q : Quad ℕ}

def term (pos : ℕ → ℕ) (v : Tracks.Rays) (x : ℕ) :=
  contacts [pos x] ((tokens 3 v).map pos)

theorem expand (pos : ℕ → ℕ) (v : Tracks.Rays) (x : Pairs) :
    Cords.both pos x v =
      (term pos v x.1.1 + term pos v x.1.2) + (term pos v x.2.1 + term pos v x.2.2) := by
  unfold term
  rw [← contacts_left,← contacts_left,← contacts_left]
  rfl

theorem limb_sum (pos : ℕ → ℕ) (v : Tracks.Rays) (n i j : ℕ) :
    Cords.both pos (limb n i j) v = term pos v i + term pos v j := by
  rw [expand,limb]
  dsimp only
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem split_sum (pos : ℕ → ℕ) (v : Tracks.Rays) (n : ℕ) (x : Pairs) (p : Pattern) :
    let q : Quad ℕ := (⟨x.1.1,x.1.2,x.2.1,x.2.2⟩ : Quad ℕ).perm p
    Cords.both pos (limb n (q.start false) (q.stop false)) v +
      Cords.both pos (limb n (q.start true) (q.stop true)) v =
      Cords.both pos x v := by
  dsimp only
  rw [limb_sum,limb_sum,expand]
  cases p <;> dsimp [Quad.start,Quad.stop,Quad.perm] <;> ac_rfl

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

namespace Bag

variable {h} (B : h.Bag)

variable {i' j' : ℕ} {q₀ : Four.Quad ℕ}

theorem summed (S : Plugs.Store) (rank : ℕ → ℕ) (v : Tracks.Rays)
    (odd : h.rank r % 2 ≠ 0) (p : Pattern) :
    Cords.both rank (h.copyAt S r p false).2.2 v +
      Cords.both rank (h.copyAt S r p true).2.2 v =
      Cords.both rank (body h S true r) v := by
  dsimp only [copyAt]
  rw [ite_eq_right odd,ite_eq_right odd]
  exact Records.split_sum rank v n (body h S true r) p

end Bag
end GMP.Panels.FrozenChart
