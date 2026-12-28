import GMP.Panels.Schedule.CutRows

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

theorem cut_home (hi : h.family.keep k i) (sub : h.members i ⊆ h.members J.val) :
    (cut h.charts (h.CutId i)).owner = h.topID J := by
  have below := (h.charts_ready.nested (h.cut_lt (h.peak J).1) (h.cut_lt hi)).mp
    ((h.contains_wall (h.peak J).1 hi).mpr sub)
  have home := h.cut_edge (h.peak J).1
  rw [cursor_outer.mpr (h.peak J).2] at home
  rw [← h.outer_id J]
  exact (h.charts_ready.cut_info (h.cut_lt hi)).2.2.1.unique (.inr ⟨home,below⟩)

theorem has_owner (hi : h.family.keep k i) :
    ∃ J : h.Peak, (cut h.charts (h.CutId i)).owner = h.topID J ∧
      h.members i ⊆ h.members J.val := by
  obtain ⟨j,hj,sub,_⟩ := h.contains hi.1
  exact ⟨⟨j,h.peak_iff.mpr hj⟩,h.cut_home hi sub,sub⟩

theorem owner_iff (hi : h.family.keep k i) :
    (cut h.charts (h.CutId i)).owner = h.topID J ↔ h.members i ⊆ h.members J.val := by
  obtain ⟨K,owner,sub⟩ := h.has_owner hi
  exact ⟨fun e => h.id_inj (owner.symm.trans e) ▸ sub,h.cut_home hi⟩

end GMP.Panels.FrozenChart

