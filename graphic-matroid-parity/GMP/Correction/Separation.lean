import GMP.Correction.History

/-!
# A committed upper position and a surviving ordinary row

The central pair occupies a single slot. The argument below treats
both copies, and applies to both rules for closing a shell.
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

variable (B : h.Bag) (Y : (B.view ε).Day Z) (side : Fin 2) (idx : Fin (k+1))

open Scene.Day

include Y in
theorem reached : (Y.item side idx).step ≤ (B.next Y).count (Y.item side idx).group := by
  by_cases lo : idx.val < k
  · have eq : idx = (⟨idx.val,lo⟩ : Fin k).castSucc := rfl
    rw [eq]
    exact B.slot_upper Y.relabel.1 (inl (side,⟨idx.val,lo⟩))
  have eq : idx = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
  rw [eq]
  have bound : (Y.item 1 (Fin.last k)).step ≤
      (B.next Y).count (Y.item 1 (Fin.last k)).group := B.slot_upper Y.relabel.1 (inr ())
  fin_cases side
  · rw [show (⟨0,by decide⟩ : Fin 2) = 0 from rfl,
      Y.meeting_info.2.2.1,Y.meeting_info.2.2.2]
    exact bound
  exact bound

include Y in
theorem reached_height (mouth : h.Mouth J (rowOf Z side (idx.val+1))) :
    idx.val+1 ≤ (B.next Y).height J := by
  obtain ⟨q,read,mem⟩ := mouth
  have eq := Sum.inr.inj (Option.some.inj (read.symm.trans (Y.read side idx)))
  subst q
  have grade := (Y.row side (i := idx.val+1) idx.isLt).2.symm.trans (h.degree (Y.read side idx))
  have level := grade.le.trans (min_le_left _ _)
  have hit := B.reached Y side idx
  rw [mem] at hit
  rw [altitude,mem,h.peak_birth] at level
  exact level.trans (Nat.add_le_add_left hit _)

include Y in
theorem apart_target (standing : (B.next Y).ordinary ε idx.val w) :
    h.Apart (rowOf Z side (idx.val+1)) w := by
  by_cases s : h.crest (rowOf Z side (idx.val+1)) = 0
  · exact .inl s
  right
  intro eq
  obtain ⟨J,mouth,tag⟩ := h.mouth_of_crest
    (B.known (Y.row side (i := idx.val+1) idx.isLt).1) (Nat.pos_of_ne_zero s)
  have wlow := (h.crest_iff ((B.next Y).known standing.1)).mp (eq.trans tag)
  have gap := ((B.next Y).shield standing.1 standing.2.2 wlow).1
  rw [standing.2.1] at gap
  exact (Nat.not_le_of_lt gap) ((Nat.le_succ _).trans (B.reached_height Y side idx mouth))

end Bag
end GMP.Panels.FrozenChart
