import GMP.Panels.Schedule.OwnerCase
import GMP.Panels.Schedule.JournalExit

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


open Commit

/-- The charged ledger retains one terminal per maximal shell. The
addresses of unused or nonmaximal names need not carry a terminal. -/
structure LedgerOK (B : h.Bag) (ε : Bool) (u : Ledger) : Prop where
  size : u.size = GMP.Tree.capacity n m
  count : ∀ J, (terminal u (h.topID J)).1 = B.count (.inl J)
  name : ∀ J (used : 0 < B.count (.inl J)),
    (terminal u (h.topID J)).2.1 = 2*num (B.anchor J used)
  closed : ∀ J, (terminal u (h.topID J)).2.2 = true ↔ B.Closed ε J
  other : ∀ i, (∀ J, i ≠ h.topID J) → terminal u i = vacant

variable {ε : Bool} {u : Ledger} {bits : Array Bool} {xs : List (Row n m)} {B}

theorem LedgerOK.inside (v : B.LedgerOK ε u) (J : h.Peak) : h.topID J < u.size := by
  rw [v.size]
  exact h.top_inside J

theorem LedgerOK.clear (v : B.LedgerOK ε u) :
    Journal.Clear (h.book bits) u xs := by
  intro i r _ hit
  obtain ⟨high,rfl⟩ := hit
  rw [h.book_info] at high ⊢
  obtain ⟨J,_,eq⟩ := h.shell_owner (Nat.le_of_not_gt high)
  rw [eq]
  exact v.inside _

theorem LedgerOK.admitted (v : B.LedgerOK ε u) :
    Admitted (h.book bits) h.order h.pack.2.2 h.lists u xs := by
  intro r _
  constructor
  · rw [Book.simple,h.book_info]
    exact fun high => h.book_lists bits (Nat.le_of_not_gt high)
  · rw [h.book_info]
    intro high
    obtain ⟨J,_,eq⟩ := h.shell_owner (Nat.le_of_not_gt high)
    rw [eq]
    exact h.listed _
  · rw [h.book_info]
    intro high
    obtain ⟨J,_,eq⟩ := h.shell_owner (Nat.le_of_not_gt high)
    rw [eq]
    exact v.inside _

end Bag

end GMP.Panels.FrozenChart

