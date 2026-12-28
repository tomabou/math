import GMP.Panels.Bag
import GMP.Panels.SheetGrowth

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

namespace Bag

variable {h} (B : h.Bag)

variable {q : h.Batch}

noncomputable def insertDay (ok : q.Regular B.table) : h.Bag :=
  ⟨B.days+1,B.log.push q,(B.log.extend q B.reg ok).1⟩

theorem table_next (ok : q.Regular B.table) :
    (B.insertDay ok).table = Residue.after B.table q.frame :=
  (B.log.extend q B.reg ok).2

theorem count_mono (ok : q.Regular B.table) (g : h.Group) :
    B.count g ≤ (B.insertDay ok).count g :=
  (B.log.tail q).height g

theorem spent_next (ok : q.Regular B.table) :
    (B.insertDay ok).spent = B.spent ∪ q.spent := B.log.spent q

theorem spent_mono (ok : q.Regular B.table) : B.spent ⊆ (B.insertDay ok).spent :=
  (B.log.tail q).spent

theorem free_mono (ok : q.Regular B.table) : (B.insertDay ok).free ⊆ B.free :=
  Finset.sdiff_subset_sdiff Subset.rfl (B.spent_mono ok)

theorem slot_lower (ok : q.Regular B.table) (i : Scene.Day.Cell k) :
    B.count (q.slot i).group < (q.slot i).step :=
  Roll.outside B.reg (B.insertDay ok).reg i

theorem slot_upper (ok : q.Regular B.table) (i : Scene.Day.Cell k) :
    (q.slot i).step ≤ (B.insertDay ok).count (q.slot i).group :=
  (q.height_at i).trans ((B.log.head q).height _)

theorem interval (ok : q.Regular B.table) {g : h.Group} {i : ℕ} :
    (∃ j, (q.slot j).group = g ∧ (q.slot j).step = i) ↔
      B.count g < i ∧ i ≤ (B.insertDay ok).count g := by
  constructor
  · rintro ⟨j,rfl,rfl⟩
    exact ⟨B.slot_lower ok j,B.slot_upper ok j⟩
  rintro ⟨l,u⟩
  exact B.log.previous q l u (B.insertDay ok).reg

theorem origin_fresh (ok : q.Regular B.table) (i : Fin 2) :
    (q.origin i).val ∈ B.free :=
  mem_sdiff.mpr ⟨(q.origin i).property,Roll.outside_root (B.insertDay ok).reg i⟩

theorem origin_spent (ok : q.Regular B.table) (i : Fin 2) :
    (q.origin i).val ∈ (B.insertDay ok).spent :=
  (B.log.head q).spent (Sheet.spent_iff.mpr ⟨i,rfl⟩)

end Bag
end GMP.Panels.FrozenChart

