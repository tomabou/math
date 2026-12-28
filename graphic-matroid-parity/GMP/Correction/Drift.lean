import GMP.Correction.Flight

/-! # A fixed rectangle with a scalar profile for each upper position -/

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

namespace Bag
variable {h}

def ordinary (B : h.Bag) (ε : Bool) (d : ℕ) (w : Row n m) :=
  B.sense ε w ∧ h.rank w = d ∧ h.suspended w = false

def Drift (A B : h.Bag) (ε : Bool) (d : ℕ) (cut : Anchor.Cuts)
    (lane limit : ℕ) (axes : Row n m → List ℕ) :=
  ∀ e : h.Badge, B.sense ε e.row → h.rank e.row = d+1 →
    Expansion cut lane limit (B.ordinary ε d) axes
      (fun w => (A.view ε).physical.A e (h.token w))
      (fun w => (B.view ε).physical.A e (h.token w))

def ShowsPair (A B : h.Bag) (ε : Bool) (d : ℕ) (cut : Anchor.Cuts)
    (lane : ℕ) (axes : Row n m → List ℕ) (Z : Positions (Row n m)) :=
  ∀ β : Fin 2, ∃ ys, (∀ x ∈ ys, cut lane x) ∧
    ∀ w, B.ordinary ε d w →
      (A.view ε).physical.A (h.realToken (rowOf Z β (d+1))) (h.token w) =
        Channels.contacts (axes w) ys

variable (Y : (B.view ε).Day Z) (admissible : d < k+1)
  (hs : A.Drift B ε d cut lane limit axes)

include Y hs in
theorem Drift.retained (on : B.sense ε e₀.row) (le : h.rank e₀.row = d+1) :
    Expansion cut lane limit ((B.next Y).ordinary ε d) axes
      (fun w => (A.view ε).physical.A e₀ (h.token w))
      (fun w => (B.view ε).physical.A e₀ (h.token w)) :=
  (hs e₀ on le).on (fun _ v => ⟨B.next_live Y v.1,v.2⟩) (fun _ c => c)

include hs admissible in
theorem Drift.advance (marked : A.ShowsPair (B.next Y) ε d cut lane axes Z) :
    A.Drift (B.next Y) ε d cut lane limit axes := by
  intro r live up
  have kept (β : Fin 2) : ∃ f, Flat cut lane limit f ∧
      ∀ w, (B.next Y).ordinary ε d w →
        (B.view ε).physical.A (h.realToken (rowOf Z β (d+1))) (h.token w) = sumOn f (axes w) := by
    obtain ⟨cols,bounds,eq⟩ := marked β
    obtain ⟨before,grade⟩ := Y.upper β (i := d+1) admissible
    exact (hs.retained Y (e₀ := h.realToken (rowOf Z β (d+1))) before grade).column bounds eq
  apply Expansion.pivot (Y.track.path.pivot d admissible) ((B.view ε).physical.A r) h.token
    (hs.retained Y (B.next_live Y live) up) (kept 0) (kept 1)
  intro w hw
  exact (B.advance Y).action d admissible r (h.token w) live hw.1 up hw.2.1

end Bag
end GMP.Panels.FrozenChart
