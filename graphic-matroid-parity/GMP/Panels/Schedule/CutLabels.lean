import GMP.Panels.Schedule.CutOwner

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


open Ancestry GMP.Search.Cuts.Family

theorem deep_proper (sub : h.members i ⊂ h.members J.val) (hi : h.family.keep k i) :
    GMP.Panels.Cuts.Setup.proper h.charts.1 (h.CutId i) := by
  rw [h.proper_iff hi]
  intro top
  have pin := (h.split hi.1).2.1
  have e : i = J.val := h.frame.date.outer_unique hi (h.peak J).1 top (h.peak J).2 _
    pin (sub.1 pin)
  exact sub.2 (e ▸ Subset.rfl)

theorem proper_deep (hi : h.family.keep k i)
    (inside : ¬ h.family.outer k i)
    (sub : h.members i ⊆ h.members J.val) : h.members i ⊂ h.members J.val := by
  refine ⟨sub,fun rev => inside ?_⟩
  have id := h.charts_ready.start_inj (h.cut_lt hi) (h.cut_lt (h.peak J).1)
    (Nat.le_antisymm ((h.contains_wall hi (h.peak J).1).mpr rev).1
      ((h.contains_wall (h.peak J).1 hi).mpr sub).1)
  rw [h.frame.date.cid_inj hi (h.peak J).1 id]
  exact (h.peak J).2

theorem proper_label (on : GMP.Panels.Cuts.Setup.proper h.charts.1 i) :
    ∃ J : h.Peak, ∃ f : h.descendants J.val,
      i = h.CutId f.val ∧ (cut h.charts i).owner = h.topID J := by
  obtain ⟨j,hj,inner,rfl⟩ := h.proper_cases on
  obtain ⟨J,own,sub⟩ := h.has_owner hj
  exact ⟨J,⟨j,hj,h.proper_deep hj inner sub⟩,rfl,own⟩

end GMP.Panels.FrozenChart

