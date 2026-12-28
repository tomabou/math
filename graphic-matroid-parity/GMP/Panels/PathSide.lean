import GMP.Panels.PathValue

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


theorem glyph_uses {V : Type} [DecidableEq V] {u : Physical.Code V} {x : V}
    (nz : glyph u x ≠ 0) : Physical.Uses u x := by
  by_contra no
  rw [Physical.Uses,not_or] at no
  simp [glyph,no.1,no.2] at nz

theorem side_isolation (u : h.Decomposes x C) :
    h.Decomposes x (fun z => if (config G.matrix s).base z = (config G.matrix s).base x
      then C z else 0) := by
  constructor
  · funext i
    rw [coefficients]
    by_cases side : (config G.matrix s).base i = (config G.matrix s).base x
    · apply Eq.trans _ (congrFun u.1 i)
      refine sum_congr rfl (fun z _ => ?_)
      by_cases hit : glyph (h.code z) i = 0
      · simp [hit]
      rw [ite_eq_left ((h.physical.side _ _ (glyph_uses hit)).symm.trans side)]
    have ne : x ≠ i := by rintro rfl; exact side rfl
    rw [atom,ite_eq_right ne]
    apply sum_eq_zero
    intro z _
    by_cases hit : glyph (h.code z) i = 0
    · simp [hit]
    have diff := mt (Eq.trans (h.physical.side _ _ (glyph_uses hit))) side
    rw [ite_eq_right diff,zero_mul]
  intro z nz
  dsimp only at nz
  split at nz
  · exact u.2 _ nz
  contradiction

theorem path_side (run : Change.Lineage G.matrix s t h.code)
    (nz : h.pathMark x y ≠ 0) :
    (config G.matrix s).base y = (config G.matrix s).base x := by
  rw [pathMark] at nz
  split at nz
  · next e =>
    obtain ⟨_,u,hit⟩ := e
    have same := congrFun (h.decompose_unique run u (h.side_isolation u)) y
    split at same
    · assumption
    contradiction
  contradiction

end GMP.Panels.FrozenChart
