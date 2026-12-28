import GMP.Panels.GlyphSane
import GMP.Panels.CodeForest
import GMP.Panels.UnlistedTrace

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


theorem label_nonzero (run : Change.Lineage G.matrix s t h.code) (scan : t.Listed x) :
    glyph (h.code x) ≠ 0 := by
  have labeled : (h.code x).1 ≠ none := by
    intro miss
    rcases Charted.sane run x miss with dead|tip
    · exact Bool.noConfusion ((h.live x scan).symm.trans dead)
    exact h.untipped scan tip
  obtain ⟨i,left⟩ := Option.ne_none_iff_exists'.mp labeled
  have right : (h.code x).2 ≠ some i := by
    intro r
    obtain ⟨f,up⟩ := (h.codeForest run).rank
    exact lt_irrefl _ (up (x := x) (Prod.ext left r))
  intro e
  have bad := congrFun e i
  simp [glyph,left,right] at bad

end GMP.Panels.FrozenChart

