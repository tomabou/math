import GMP.Panels.Schedule.AgendaOld
import GMP.Panels.Schedule.Dates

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


variable {B : h.Bag} {ε : Bool} {d : Dates} {L : Links}

theorem release (J : h.Peak) (x : Node n m) (B : h.Bag) :
    Allows P.valid.forest (GMP.Panels.Cuts.past P.valid.forest (B.dueDate J).1 (P.scheme.ids (h.topID J)))
      (B.dueDate J).2 (h.stamp x) ↔ B.permits J x := by
  by_cases used : 0 < B.count (.inl J)
  · rw [B.dueDate_active used]
    exact (P.permit_iff J (B.height J) (B.anchor J used) x).trans
      ⟨fun e _ => e,fun permits => permits used⟩
  have quiet := Nat.eq_zero_of_not_pos used
  rw [B.dueDate_quiet quiet]
  refine iff_of_true ?_ (B.vacant_permits quiet _)
  intro i mem
  exact (Nat.not_lt_zero _ (mem_past.mp mem).2).elim

theorem enabled (timed : B.InTime ε d) (live : Due P.scheme d L)
    (still : ¬B.Closed ε J) (mx : x ∈ h.members J.val) :
    Live L (h.stamp x) ↔ B.permits J x := by
  rw [live _ (h.stamp_lt x),← P.release J]
  constructor
  · intro all
    have use := all _ (P.counted J)
    rw [timed J still] at use
    exact use
  intro allows i lt r mem covered
  obtain ⟨K,f,rfl,rfl,_⟩ := P.past_label lt mem
  have other := f.property.2.1 ((P.covered f.property.1 x).mp covered)
  have eq : K = J := Subtype.ext (h.frame.date.outer_unique (h.peak K).1 (h.peak J).1
    (h.peak K).2 (h.peak J).2 x other mx)
  subst K
  rw [timed J still] at mem ⊢
  exact allows _ mem covered

end Calendar

end GMP.Panels.FrozenChart
