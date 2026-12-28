import GMP.Panels.Schedule.CutUnits
import GMP.Panels.Schedule.CutValid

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

/-- Layout facts retained once the charged boot routine has returned. -/
structure Calendar (h : FrozenChart G s t k a) where
  valid : GMP.Panels.Cuts.Setup.Valid h.charts.1 (6*GMP.Tree.capacity n m)
  scheme : GMP.Panels.Cuts.Scheme valid.forest
  ranks : GMP.Panels.Cuts.Map (numRows n m)
  count : scheme.count = h.charts.1.size
  items : ∀ i < scheme.count, ∀ j, j ∈ scheme.ids i ↔
    GMP.Panels.Cuts.Setup.proper h.charts.1 j ∧ (GMP.Panels.Cuts.Setup.node h.charts.1 j).owner = i
  names : GMP.Panels.Cuts.Inverse.Covers h.units ranks

def stamp (x : Node n m) := (Ancestry.raw h.charts (num x)).rank

theorem stamp_lt (x : Node n m) : h.stamp x < 6*GMP.Tree.capacity n m :=
  h.charts_ready.rank_lt (GMP.Search.Names.bound x)

namespace Calendar

variable {h} (P : h.Calendar)

theorem counted (J : h.Peak) : h.topID J < P.scheme.count := by
  rw [P.count,h.table_size,← h.outer_id J]
  exact h.cut_lt (h.peak J).1

theorem listed (J : h.Peak) (f : h.descendants J.val) :
    h.CutId f.val ∈ P.scheme.ids (h.topID J) := by
  rw [P.items _ (P.counted J),cut_node h.charts]
  exact ⟨h.deep_proper f.property.2 f.property.1,h.cut_home f.property.1 f.property.2.1⟩

theorem locate (lt : i < P.scheme.count) (mem : j ∈ P.scheme.ids i) :
    ∃ J : h.Peak, ∃ f : h.descendants J.val,
      i = h.topID J ∧ j = h.CutId f.val := by
  rw [P.items _ lt,cut_node h.charts] at mem
  obtain ⟨J,f,eq,own⟩ := h.proper_label mem.1
  exact ⟨J,f,mem.2.symm.trans own,eq⟩

end Calendar

end GMP.Panels.FrozenChart
