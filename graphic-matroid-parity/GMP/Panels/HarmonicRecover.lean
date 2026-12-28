import GMP.Panels.HarmonicMark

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


theorem recover (run : Change.Lineage G.matrix s t h.code) (live : h.Carrier C)
    (kill : h.Killed C) (nz : glyph (h.code x) ≠ 0) :
    C x = ∑ i, h.majorPart C i * h.pathMark i x := by
  let E := fun z => ∑ i, h.majorPart C i * h.pathMark i z
  have eq (v : Node n m) : h.coefficients E v = h.majorPart C v := by
    have term (i : Node n m) :
        h.majorPart C i * h.coefficients (h.pathMark i) v = h.majorPart C i * atom i v := by
      by_cases valid : h.major i
      · rw [(h.mark_decomposes run valid).1]
      simp [majorPart,valid]
    unfold coefficients
    simp only [E,sum_mul,mul_assoc]
    rw [sum_comm]
    unfold coefficients at term
    simp only [← mul_sum,term]
    simp [atom]
  have zero (v : Node n m) : ∑ z, (C - E) z * glyph (h.code z) v = 0 := by
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr ((h.concentrate run live kill v).trans (eq v).symm)
  exact sub_eq_zero.mp (Charted.independent run (C - E) zero x nz)

end GMP.Panels.FrozenChart
