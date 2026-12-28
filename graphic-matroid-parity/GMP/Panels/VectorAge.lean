import GMP.Panels.PathSide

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


theorem early_color (p : h.Plug) (early : ¬ h.future p = true) :
    Layout.exterior h.tipColor (h.projectPlug p) = Layout.color h.tipColor p := by
  rcases p with ⟨g,j,C⟩|p
  · have z : j = 0 := by simpa [future,UMP.Shell.Chain.later] using early
    change 1 - h.tipColor g = if j % 2 = h.tipColor g then 1 else 0
    have cap : h.tipColor g ≤ 1 := Nat.sub_le _ _
    rw [z]
    split <;> omega
  rfl

theorem ordinary_data (nz : h.ordinarySignal c₁ x ≠ 0) :
    h.level x = h.age c₁ ∧ (config G.matrix s).base x = h.polarity c₁ := by
  cases c₁ with
  | none => exact (nz rfl).elim
  | some p =>
    rw [ordinarySignal] at nz
    split at nz
    · exact (nz rfl).elim
    next early =>
      simp only [Layout.Ports.vector] at nz
      split at nz
      · next ok =>
        have level : h.level x = Layout.stage h.birth (2*k+1) (h.projectPlug p) := ok.1
        have side : h.side x = Layout.exterior h.tipColor (h.projectPlug p) := ok.2
        rw [h.early_color p early] at side
        constructor
        · exact level.trans (UMP.Shell.Chain.age_keep p early).symm
        rw [polarity,← side,FrozenChart.side]
        cases (config G.matrix s).base x <;> rfl
      contradiction

theorem stencil_point (nz : h.stencil c₁ x ≠ 0) :
    ∃ y, h.ordinarySignal c₁ y ≠ 0 ∧ Physical.Uses (h.code y) x := by
  obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨y,left_ne_zero_of_mul hit,glyph_uses (right_ne_zero_of_mul hit)⟩

theorem stencil_side (nz : h.stencil c₁ x ≠ 0) :
    (config G.matrix s).base x = h.polarity c₁ := by
  obtain ⟨_,hit,use⟩ := h.stencil_point nz
  exact (h.physical.side _ _ use).trans (h.ordinary_data hit).2

end GMP.Panels.FrozenChart
