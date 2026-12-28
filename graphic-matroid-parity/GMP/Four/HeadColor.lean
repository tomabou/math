import GMP.Four.Equal

/-!
# The color of an obstruction to the chosen pairing

An obstruction is a cut crossing both auxiliary paths. If its
anchor is earlier than the first split, compare it directly with
the cuts giving the split. For a later anchor use the distinction
between its two free edges and the common witnesses of the cut.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem earlier_color (h : m.Sound) (prev : m.Below d) (le : d ≤ m.k)
    (early : m.Early y d p) (tint : m.Tinted y d p c)
    (cut : m.EarlyCut d A) (bad : (m.aux y p).Both (m.value A)) : m.cuts.color A = c := by
  have same (B : U) (l : m.cuts.level B = d) (e : (m.row y).Split (m.value B) p) :
      m.cuts.color B = m.cuts.color A :=
    crossing h prev le early.prior (earlyCut h le l) cut (e.cross bad)
  rcases tint.uniform with un|mono
  · have g : Mono m.cuts.color (m.group d y) (m.cuts.color A) :=
      fun B q => same B q.1 (un B q)
    exact (m.cuts.mono early.active g).symm.trans tint.name
  · obtain ⟨B,l,e⟩ := early.chosen
    exact (same B l e).symm.trans (mono B ⟨l,e.1⟩)

theorem later_color (h : m.Sound) (prev : m.Below i) (lt : d < m.base A)
    (hi : m.base A < i) (a : (m.rep A).Duo x z)
    (early : m.Early y d p) (tint : m.Tinted y d p c) (bad : (m.aux y p).Both (m.value A)) :
    m.cuts.color A = c := by
  have free (s) (hs : s ∈ m.rep A) : m.Free (d+1) s := by
    rcases a.all hs with rfl|rfl
    · exact (h.free a).le lt
    · exact (h.free a.swap).le lt
  obtain ⟨r,s,pair,first,val⟩ := free_pair h (prev.le (lt.trans hi).le) early tint free bad
  apply color h pair
  intro j z
  obtain ⟨_,ok⟩ := prev j (z.level.trans_lt hi)
  have γ := ok.located.color (z.pair h pair) d (lt.trans_eq z.level.symm) first
  exact γ.symm.trans val

theorem before_color (h : m.Sound) (prev : m.Below i)
    (early : m.Early y d p) (tint : m.Tinted y d p c) (le : d ≤ m.k) (lt : d < i)
    (level : m.cuts.level A + d ≤ m.length)
    (anchor : ∀ {x z}, (m.rep A).Duo x z → m.base A < i)
    (bad : (m.aux y p).Both (m.value A)) : m.cuts.color A = c := by
  by_cases e : m.EarlyCut d A
  · exact earlier_color h (prev.le lt.le) le early tint e bad
  have pair : ∃ x z, (m.rep A).Duo x z ∧ d ≤ m.base A := by
    by_contra! no
    exact e ⟨level,fun r => no _ _ r⟩
  obtain ⟨x,z,a,b⟩ := pair
  obtain ⟨B,f,_⟩ := early.chosen
  have ne := h.parity a B
  exact later_color h prev (by omega) (anchor a) a early tint bad

end Scene
end GMP.Four
