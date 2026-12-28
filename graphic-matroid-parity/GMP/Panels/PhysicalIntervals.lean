import GMP.Panels.PhysicalNamesTree
import GMP.Panels.CutFamily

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

theorem contains_raw (hi : h.family.keep k i) (x : Node n m) :
    GMP.Panels.Cuts.Within (cut h.charts (h.CutId i)) (Ancestry.raw h.charts (num x)).rank ↔
      x ∈ h.members i := by
  rw [GMP.Panels.Cuts.Within,h.charts_ready.contains (h.cut_lt hi) (GMP.Search.Names.bound x)]
  have e := h.name_edge x
  have iff := h.cursor_iff hi (.raw x) trivial
  constructor
  · intro below
    rcases below.last with eq|⟨prior,_⟩
    · have d : h.CutId i < 2*GMP.Tree.capacity n m := h.cut_lt hi
      change h.CutId i = 2*GMP.Tree.capacity n m + num x at eq
      omega
    rw [e.tab] at prior
    exact (mem_chain.mp (iff.mp prior)).2.1 (mem_singleton_self _)
  intro mx
  exact .step (iff.mpr (mem_chain.mpr ⟨hi,singleton_subset_iff.mpr mx,by simp⟩)) e

theorem contains_wall (hi : h.family.keep k i) (hj : h.family.keep k j) :
    GMP.Panels.Cuts.Within (cut h.charts (h.CutId i)) (cut h.charts (h.CutId j)).start ↔
      h.members j ⊆ h.members i := by
  rw [GMP.Panels.Cuts.Within,h.charts_ready.nested (h.cut_lt hi) (h.cut_lt hj)]
  have e := h.cut_edge hj
  have iff := h.cursor_iff hi (.wall j) hj.1
  constructor
  · intro below
    rcases below.last with eq|⟨prior,_⟩
    · rw [h.frame.date.cid_inj hi hj eq]
    rw [e.tab] at prior
    exact (mem_chain.mp (iff.mp prior)).2.1
  intro sub
  by_cases same : i = j
  · rw [same]; exact .here
  exact .step (iff.mpr (mem_chain.mpr ⟨hi,sub,fun e => same
    (GMP.Search.Cuts.Token.wall.inj e).symm⟩)) e

end GMP.Panels.FrozenChart
