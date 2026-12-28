import GMP.Panels.Schedule.Withdrawal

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

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

open Scene.Day


def cutOff (ε : Bool) (r : Row n m) : Prop := ∃ J, h.belongs J r ∧ B.Closed ε J

theorem cutOff_at (read : h.unpack r = some (.inr d)) :
    B.cutOff ε r ↔ d.group ∈ B.closed ε := by
  simp only [cutOff,h.belongs_iff read,B.closed_iff]

theorem cutOff_root {z : ↥h.roots} (read : h.unpack r = some (.inl z)) :
    ¬ B.cutOff ε r := by
  rintro ⟨_,⟨_,other,_⟩,_⟩
  rw [read] at other
  cases other

theorem cutOff_before (on : B.sense ε r) : ¬ B.cutOff ε r := by
  rintro ⟨J,⟨d,read,g⟩,cl⟩
  exact ((((B.at_draft read).mp on).2 J g).1 cl)

theorem remains (paired : Commit.Corridor.Paired (k+1) Z)
    (on : B.sense ε r) :
    (B.next Y).retained ε r ↔ ¬h.withdrawn Z r ∧ ¬(B.next Y).cutOff ε r := by
  rcases read : h.unpack r with _|z|d
  · rw [sense,read] at on
    exact on.elim
  · have before := (B.at_root read).mp on
    rw [(B.next Y).retained_root read,Y.withdrawn_source paired read,
      and_iff_left ((B.next Y).cutOff_root read)]
    have eq : (B.next Y).spent = B.spent ∪ Y.sheet.spent := B.spent_next Y.relabel.1
    simp only [free,eq,mem_sdiff,mem_union] at before ⊢
    tauto
  have old := ((B.at_draft read).mp on).1
  rw [(B.next Y).retained_at read,(B.next Y).cutOff_at read,Y.withdrawn_item paired read,
    B.interval Y.relabel.1]
  simp only [old,true_and,not_le]
  rfl

end Bag

end GMP.Panels.FrozenChart

