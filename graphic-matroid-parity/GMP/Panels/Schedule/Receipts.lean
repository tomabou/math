import GMP.Panels.Schedule.Ledger
import GMP.Shell.Close

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

namespace Bag

variable {h} (B : h.Bag)


open Commit GMP.Shell.Close
open scoped symmDiff

namespace LedgerOK

variable {B} {ε : Bool} {L : Ledger} (paid : B.LedgerOK ε L)
include paid

theorem located (pos : 0 < (Commit.terminal L i).1) :
    ∃ J, i = h.topID J := by
  by_contra! none
  rw [paid.other _ none] at pos
  exact (Nat.lt_irrefl 0 pos).elim

theorem deposited (used : 0 < B.count (.inl J)) :
    let r := refs a.positions L (h.topID J)
    (r.1 < m+1+a.gates.size ∧ r.2 < m+1+a.gates.size) ∧
    h.value r.1 ∆ h.value r.2 = part h.group B.proposal (.inl J) := by
  obtain ⟨a₁,b₁⟩ := h.toSnapshot.exit (h.peak J).1 (B.scanned_anchor used).1
  obtain ⟨a₂,b₂⟩ := h.toSnapshot.entrance (h.peak J).1 (h.peak J).2
  dsimp only [refs]
  rw [paid.name J used,Nat.mul_div_cancel_left _ (by decide : 0 < 2),B.anchor_at used]
  exact ⟨⟨a₁,a₂⟩,congrArg₂ symmDiff b₁ b₂⟩

theorem safe : GMP.Shell.Close.Ready a.positions L a.gates m := by
  intro i _ pos
  obtain ⟨J,rfl⟩ := paid.located pos
  rw [paid.count] at pos
  exact (paid.deposited pos).1

theorem effect_at (J : h.Peak) :
    contribution h.value a.positions L (h.topID J) =
      part h.group B.proposal (.inl J) := by
  rw [contribution,paid.count]
  split
  · next used => exact (paid.deposited used).2
  next off =>
    have quiet := Nat.eq_zero_of_not_pos off
    rw [B.count_at] at quiet
    exact (card_eq_zero.mp quiet).symm

end LedgerOK

end Bag

end GMP.Panels.FrozenChart
