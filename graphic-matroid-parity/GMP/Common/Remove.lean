import GMP.Common.Bundle
import GMP.Panels.HarmonicMark
import GMP.Panels.GlyphLive

/-!
# Removing the first label of a path
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix
open GMP.Trail GMP.Search.Names

variable {v w p q : Node n m} {L : Library}
  {l u₁ u₂ : List (Node n m × Node n m)} {r : ℕ → Node n m}

theorem singleton_value (x : Node n m) : h.coefficients (atom x) = glyph (h.code x) := by
  funext y
  simp [coefficients,atom,ite_mul]

theorem plus_value (C D : SignalSpace n m) :
    h.coefficients (C+D) = h.coefficients C + h.coefficients D := by
  funext z
  simp only [coefficients,Pi.add_apply,add_mul,sum_add_distrib]

theorem end_label (run : Change.Lineage G.matrix s t h.code) (listed : t.Listed x)
    (code : h.code x = (some v,none)) : h.pathMark v = atom x := by
  apply h.path_value run
  constructor
  · rw [h.singleton_value,code]
    funext y
    exact glyph_unit v y
  intro y nz
  obtain rfl : x = y := by simpa [atom] using nz
  exact h.label_nonzero run listed

theorem step_label (run : Change.Lineage G.matrix s t h.code) (listed : t.Listed x)
    (code : h.code x = (some v,some w)) :
    h.pathMark v = atom x + h.pathMark w := by
  have major := h.primary _ ((h.codeForest run).paired (x := x)
    (show (h.code x).2 = some w from congrArg Prod.snd code)).1
  have next := h.mark_decomposes run major
  apply h.path_value run
  constructor
  · rw [h.plus_value,h.singleton_value,next.1,code]
    funext y
    change glyph (Physical.both (Physical.unit v) (Physical.unit w)) y + atom w y = atom v y
    rw [glyph_both,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  intro y nz
  by_cases eq : x = y
  · subst y
    exact h.label_nonzero run listed
  exact next.2 _ (by simpa [atom,eq] using nz)

theorem restrict_atom (inside : x ∈ h.members i) : h.limitTo i (atom x) = atom x := by
  funext y
  by_cases eq : x = y
  · subst y
    rw [limitTo,ite_eq_left inside]
  simp [atom,eq,limitTo]

theorem restrict_plus (C D : SignalSpace n m) :
    h.limitTo i (C+D) = h.limitTo i C + h.limitTo i D := by
  funext y
  by_cases my : y ∈ h.members i <;> simp [limitTo,my]

end GMP.Panels.FrozenChart
