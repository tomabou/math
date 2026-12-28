import GMP.Panels.Schedule.Posts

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

open Commit

namespace Scene.Day

variable {h} {P : h.Scene} {Z : Positions (Row n m)} (Y : P.Day Z)


variable {bits : Array Bool}

include Y

theorem issued_at (paired : Corridor.Paired (k+1) Z)
    (mem : r ∈ sequenceOf Z (k+1))
    (on : Journal.Writes (h.book bits) (h.topID J) r) :
    ∃ i, h.unpack r = some (.inr (Y.sheet.slot i)) ∧ (Y.sheet.slot i).group = .inl J ∧
      ((h.book bits).info r.val).step = (Y.sheet.slot i).step := by
  obtain ⟨d,read,g⟩ := h.write_iff.mp on
  obtain ⟨i,rfl⟩ := Y.entry_item paired mem read
  exact ⟨i,read,g,h.step_of read g⟩

theorem issue (i : Cell k) (group : (Y.sheet.slot i).group = .inl J) :
    Journal.Writes (h.book bits) (h.topID J) (pick Z i) ∧
      ((h.book bits).info (pick Z i).val).step = (Y.sheet.slot i).step :=
  ⟨h.write_iff.mpr ⟨_,Y.pick_read i,group⟩,h.step_of (Y.pick_read i) group⟩

end Scene.Day

end GMP.Panels.FrozenChart

