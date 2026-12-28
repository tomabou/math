import GMP.Panels.VectorSupport
import GMP.Panels.GlyphLineage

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


variable (run : Change.Lineage G.matrix s t h.code)

include run

theorem decompose_unique (u : h.Decomposes x C) (v : h.Decomposes x E) : C = E := by
  have zsum (a : Node n m) : ∑ z, (C - E) z * glyph (h.code z) a = 0 := by
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun (u.1.trans v.1.symm) a)
  have same := Charted.independent run (C - E) zsum
  funext z
  by_cases off : glyph (h.code z) = 0
  · exact (not_not.mp (mt (u.2 z) (not_not.mpr off))).trans
      (not_not.mp (mt (v.2 z) (not_not.mpr off))).symm
  exact sub_eq_zero.mp (same z off)

theorem path_value (u : h.Decomposes x C) : h.pathMark x = C := by
  funext z
  rw [pathMark]
  split
  · next e =>
    obtain ⟨E,v,nz⟩ := e
    rw [h.decompose_unique run u v]
    exact (Pf.nonzero _ nz).symm
  · next no =>
    exact (not_not.mp (fun bad : C z ≠ 0 => no ⟨C,u,bad⟩)).symm

end GMP.Panels.FrozenChart

