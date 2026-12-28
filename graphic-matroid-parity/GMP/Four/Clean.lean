import GMP.Four.Tint

/-!
# A free edge and all lower tree cuts

We prove the single-edge assertion first. For lower cuts the
anchor is already available to the induction. This suffices
to localize each auxiliary path for the third assertion.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem clean (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p) :
    m.Clean y p := by
  intro x f bad
  rcases a with ⟨rfl,t⟩|⟨d,lt,e⟩
  · exact t.none _ bad
  obtain ⟨A,lv,k⟩ := e.chosen
  exact no_single h (prev.le lt.le) e.prior lv (f.le lt) (k.cross bad).flip

theorem first_cases (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p)
    (level : m.cuts.level A + m.low.level y ≤ m.length)
    (anchor : ∀ {x z}, (m.rep A).Duo x z → m.base A < m.low.level y)
    (bad : (m.aux y p).Both (m.value A)) : m.cuts.color A = m.low.color y := by
  by_cases t : m.Trivial y
  · rw [t.original a] at bad
    exact (t.none _ bad).elim
  rcases a with ⟨_,g⟩|⟨d,lt,e⟩
  · contradiction
  exact before_color (A := A) h prev e (tint h prev e t)
    (lt.le.trans (h.range _)) lt (by omega) anchor bad

theorem leg_local (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p)
    (i : Bool) :
    m.Same (m.low.level y) (some (m.low.color y))
      ((m.aux y p).start i) ((m.aux y p).stop i) := by
  intro A lt ok
  have l := h.range y
  have sum : m.cuts.level A + m.low.level y < m.length := by unfold length; omega
  have diff : m.cuts.color A ≠ m.low.color y := fun e => ok (congrArg some e.symm)
  by_contra bad
  have no := mt ((m.row y).perm_touch p (m.value A)).mp (h.price sum diff)
  exact diff (first_cases h prev a sum.le (fun r => (h.lower r).trans lt)
    (Quad.joined no (i := i) bad))

theorem connected_color (h : m.Sound) (prev : m.Below (m.low.level y)) (a : m.Permitted y p)
    (f : m.Two y x z) (b : m.Connected y p x z) (lt : d < m.low.level y)
    (first : m.First d x z) : m.cuts.name d (m.delta d x z) = m.low.color y := by
  obtain ⟨i,l,r⟩ := b
  have eq := leg_local h prev a i
  have xl := localize h prev eq l f.fx
  have zl := localize h prev eq r f.fz
  exact first.mono lt (xl.symm.trans zl)

end Scene
end GMP.Four
