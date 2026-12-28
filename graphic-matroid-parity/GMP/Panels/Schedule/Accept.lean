import GMP.Panels.Schedule.Revised
import GMP.Panels.Schedule.Targeted
import GMP.Panels.Schedule.AgendaLive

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

open Ancestry

open GMP.Panels.Cuts

attribute [local irreducible] charts pack

namespace Calendar

variable {h} (P : h.Calendar)


variable {B : h.Bag} {ε : Bool} {d : Dates}
  {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

theorem advance (init : B.InTime ε d)
    (opn : ¬ (B.next Y).Closed ε J) (pos : 0 < (B.next Y).count (.inl J)) :
    GMP.Panels.Cuts.Advance P.valid.forest (P.scheme.ids (h.topID J)) (d (h.topID J))
      ((B.next Y).dueDate J) := by
  have old : ¬B.Closed ε J := mt (B.closed_mono Y.relabel.1) opn
  rw [init J old,(B.next Y).dueDate_active pos]
  refine ⟨(B.dueDate_height _).trans (B.height_mono Y.relabel.1 _),?_⟩
  exact (P.release _ _ _).mpr (B.anchor_permitted Y.relabel.1 (B.authorized_day Y) pos)

theorem accepted (init : B.InTime ε d)
    (opn : ¬ (B.next Y).Closed ε J) (pos : 0 < (B.next Y).count (.inl J)) :
    Consistent P.scheme d ((B.next Y).revised ε d) (true,h.topID J,(B.next Y).dueDate J) := by
  intro _
  exact ⟨P.counted J,((B.next Y).revised_in_time ε d J opn).symm,
    P.advance Y init opn pos⟩

end Calendar

end GMP.Panels.FrozenChart

