import GMP.Four.Resolved

/-!
# Valid tests for changing a pairing

A certificate is expressed at one date of the search, after
the required liveness and color tests have succeeded.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

def Excludes (m : Scene V E U Y C) (y : Y) (f : V → Bool) :=
  ∀ {p}, m.Permitted y p → ¬ (m.aux y p).Both f

theorem single (h : m.Sound) (free : m.Free (m.low.level y) x) :
    m.Excludes y (m.T.side x) := fun ok => (h.resolve ok).clean x free

theorem position (h : m.Sound) (l : m.cuts.level A + m.low.level y ≤ m.length)
    (ne : m.cuts.color A ≠ m.low.color y) :
    m.Excludes y (m.value A) := fun ok => (h.resolve ok).accurate A l ne

theorem Two.other (a : m.Two y x z) (e : m.low.level j = m.low.level y)
    (hx : m.reads x j) (hz : m.reads z j) : m.Two j x z :=
  ⟨by rw [e]; exact a.fx,by rw [e]; exact a.fz,hx,hz⟩

theorem together (h : m.Sound) (a : m.Two y x z)
    (e : m.low.level j = m.low.level y) (hx : m.reads x j) (hz : m.reads z j)
    (diff : m.low.color j ≠ m.low.color y) (ok : m.Permitted y p) :
    m.Connected y p x z := by
  by_contra ne
  obtain ⟨d,lt,first,name⟩ := different h (h.below _) ok a ne
  obtain ⟨p',k⟩ := h.choose j
  have same := (h.resolve k).located.color (a.other e hx hz) d (lt.trans_eq e.symm) first
  exact diff (same.symm.trans name)

theorem comparison (h : m.Sound) (a : m.Two y x z)
    (e : m.low.level j = m.low.level y) (hx : m.reads x j) (hz : m.reads z j)
    (diff : m.low.color j ≠ m.low.color y) :
    m.Excludes y ((Support.pair x z).bit m.T) := by
  intro p ok both
  obtain ⟨i,u,v⟩ := together h a e hx hz diff ok
  exact both i (xor_ne u v)

variable {f : V → Bool}

/-- The observed split is unique across all permissible choices. -/
theorem force (x : m.Excludes y f) (bad : (m.aux y p').Both f)
    (ok : m.Permitted y p) : (m.row y).Split f p := by
  have varied := (bad false).varies
  unfold aux at varied
  rw [Quad.perm_region] at varied
  have even := mt ((m.row y).perm_touch p' f).mpr bad.even
  obtain ⟨t,s⟩ := Quad.even_choice varied even
  by_cases e : p = t
  · exact e.symm ▸ s
  exact (x ok (s.other e)).elim

theorem forbidden (x : m.Excludes y f) (bad : (m.aux y p).Both f) :
    ¬ m.Permitted y p := fun ok => x ok bad

end Scene
end GMP.Four
