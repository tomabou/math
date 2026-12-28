import GMP.Panels.Schedule.Agenda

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


noncomputable def dueDate (J : h.Peak) : GMP.Panels.Cuts.Date :=
  if used : 0 < B.count (.inl J) then (B.height J,h.stamp (B.anchor J used)) else (0,0)

/-- Once a peak closes the filter for its descendants is irrelevant.
Its physical date may remain equal to the last preclosure date. -/
def InTime (ε : Bool) (d : GMP.Panels.Cuts.Dates) : Prop :=
  ∀ J : h.Peak, ¬B.Closed ε J → d (h.topID J) = B.dueDate J

theorem dueDate_quiet (no : B.count (.inl J) = 0) : B.dueDate J = (0,0) := by
  rw [dueDate,dite_eq_right (show ¬0 < B.count (.inl J) from no ▸ Nat.lt_irrefl _)]

theorem dueDate_active (used : 0 < B.count (.inl J)) :
    B.dueDate J = (B.height J,h.stamp (B.anchor J used)) := by
  rw [dueDate,dite_eq_left used]

theorem dueDate_height (J : h.Peak) : (B.dueDate J).1 ≤ B.height J := by
  rw [dueDate]
  split
  · exact le_rfl
  exact Nat.zero_le _

theorem dueDate_head (head : B.HeadAt J x) : B.dueDate J = (B.height J,h.stamp x) := by
  have used := B.head_pos head
  rw [B.dueDate_active used,B.head_unique (B.head used) head]

end Bag

end GMP.Panels.FrozenChart
