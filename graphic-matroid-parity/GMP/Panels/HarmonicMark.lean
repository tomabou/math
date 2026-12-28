import GMP.Panels.HarmonicSum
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


theorem mark_wave (run : Change.Lineage G.matrix s t h.code) (major : h.major x)
    (w : Harmonic.Wave t h.K0 x C) :
    h.pathMark x y = if glyph (h.code y) ≠ 0 then C y else 0 := by
  let D := fun z => if glyph (h.code z) ≠ 0 then C z else 0
  suffices good : h.Decomposes x D from congrFun (h.path_value run good) y
  have kill : h.Killed C := fun _ e => h.reply_nil w e
  constructor
  · funext v
    rw [← h.wave_part major w,← h.concentrate run (h.wave_live major w) kill]
    apply sum_congr rfl
    intro z _
    dsimp only [D]
    by_cases off : glyph (h.code z) = 0
    · simp [off]
    simp [off]
  intro z ne off
  exact ne (by simp [D,off])

theorem mark_decomposes (run : Change.Lineage G.matrix s t h.code) (major : h.major x) :
    h.Decomposes x (h.pathMark x) := by
  let C := h.wave run major
  have w := h.waveform run major
  have mark (y) : h.pathMark x y = if glyph (h.code y) ≠ 0 then C y else 0 :=
    h.mark_wave run major w
  have kill : h.Killed C := fun _ e => h.reply_nil w e
  constructor
  · funext v
    rw [← h.wave_part major w,← h.concentrate run (h.wave_live major w) kill]
    apply sum_congr rfl
    intro z _
    by_cases off : glyph (h.code z) = 0 <;> simp [mark,off,C]
  intro z ne off
  exact ne (by rw [mark]; simp [off])

end GMP.Panels.FrozenChart

