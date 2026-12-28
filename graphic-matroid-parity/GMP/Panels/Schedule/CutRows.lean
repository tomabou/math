import GMP.Panels.PhysicalIntervals
import GMP.Panels.Boot
import GMP.Panels.BagBound
import GMP.Panels.FutureRestart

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


open GMP.Search.Cuts.Family

/-- The physical cut code of a peak is its nominal bud address. -/
theorem outer_id (J : h.Peak) : h.CutId J.val = h.topID J := by
  rw [CutId,cid,ite_eq_left (h.peak J).2]
  rfl

theorem table_size : h.charts.1.size = 2*GMP.Tree.capacity n m := h.charts_ready.size.1
theorem raw_size : h.charts.2.size = GMP.Tree.capacity n m := h.charts_ready.size.2

theorem read_cut (hi : h.family.keep k i) :
    (Ancestry.cut h.charts (h.CutId i)).base = h.base i ∧
      (Ancestry.cut h.charts (h.CutId i)).parent = (h.family.cursor k (.wall i)).1 := by
  obtain ⟨b,p,_⟩ := h.charts_ready.cut_info (h.cut_lt hi)
  change _ = (Frozen.getRow a.cuts (h.CutId i)).base at b
  change _ = (Frozen.getRow a.cuts (h.CutId i)).parent at p
  rw [Ancestry.Row.base,h.recorded.active _ hi] at b
  rw [Ancestry.Row.parent,h.recorded.active _ hi] at p
  rw [base,h.labelled (h.frame.date.labeled hi.1)]
  exact ⟨b,p⟩

theorem cut_or_blank (lt : i < 2*GMP.Tree.capacity n m) :
    (∃ j, h.family.keep k j ∧ i = h.CutId j) ∨
      ((Ancestry.cut h.charts i).base = 0 ∧ (Ancestry.cut h.charts i).parent = 0) := by
  by_cases hit : ∃ j, h.family.keep k j ∧ i = h.CutId j
  · exact .inl hit
  have off := h.recorded.other i lt (fun j yes e => hit ⟨j,yes,e⟩)
  obtain ⟨b,p,_⟩ := h.charts_ready.cut_info lt
  change _ = (Frozen.getRow a.cuts i).base at b
  change _ = (Frozen.getRow a.cuts i).parent at p
  rw [Ancestry.Row.base,off] at b
  rw [Ancestry.Row.parent,off] at p
  exact .inr ⟨b,p⟩

theorem proper_iff (hi : h.family.keep k i) :
    GMP.Panels.Cuts.Setup.proper h.charts.1 (h.CutId i) ↔ ¬ h.family.outer k i := by
  change h.CutId i < h.charts.1.size ∧ (Ancestry.cut h.charts (h.CutId i)).parent ≠ 0 ↔ _
  simp only [h.table_size,h.cut_lt hi,(h.read_cut hi).2,ne_eq,cursor_outer,true_and]

theorem proper_cases (on : GMP.Panels.Cuts.Setup.proper h.charts.1 i) :
    ∃ j, h.family.keep k j ∧ ¬ h.family.outer k j ∧ i = h.CutId j := by
  have lt := on.1
  rw [h.table_size] at lt
  rcases h.cut_or_blank lt with ⟨j,hj,rfl⟩|blank
  · exact ⟨j,hj,(h.proper_iff hj).mp on,rfl⟩
  exact (on.2 blank.2).elim

end GMP.Panels.FrozenChart

