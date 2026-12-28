import GMP.Correction.Drift

/-! # Telescoping the chronological pivot sequence on a subinterval -/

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

variable {T : h.Itinerary} {cut : Anchor.Cuts} {lane limit : ℕ}
  {axes : Row n m → List ℕ} {A : h.Bag} {e₀ : h.Badge}


namespace Itinerary.Travels
variable {h} (flight : T.Travels ε B ℓ)

include flight
theorem over (bound : d < k+1) (ij : i ≤ j) (now : j ≤ ℓ.time)
    (cuts : ∀ u, i ≤ u → u < j →
      (T.spot i).ShowsPair (T.spot (u+1)) ε d cut lane axes (T.rows u)) :
    (T.spot i).Drift (T.spot j) ε d cut lane limit axes := by
  induction j, ij using Nat.le_induction with
  | base => exact fun _ _ _ => Expansion.id _ _ _ _ _ _
  | succ j before ih =>
    have prior := ih (Nat.le_of_succ_le now)
      (fun u lo hi => cuts u lo (Nat.lt_succ_of_lt hi))
    obtain ⟨Y,eq⟩ := flight.step j now
    have marked := cuts j before (Nat.lt_succ_self j)
    rw [eq] at marked ⊢
    exact prior.advance Y bound marked

theorem whole (bound : d < k+1) (old : i ≤ ℓ.time)
    (cuts : ∀ u, i ≤ u → u < ℓ.time →
      (T.spot i).ShowsPair (T.spot (u+1)) ε d cut lane axes (T.rows u)) :
    (T.spot i).Drift B ε d cut lane limit axes := by
  rw [← flight.stop]
  exact flight.over bound old le_rfl cuts

end Itinerary.Travels
end GMP.Panels.FrozenChart
