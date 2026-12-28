import GMP.Four.Subset

/-!
# The first distinction at the anchor level

If the two head supports differ they are monochromatic. If they
agree, every distinction is balanced. Two distinct balanced
splits force one color by the crossing lemma.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem split_same (h : m.Sound) (prev : m.Below d) (le : d ≤ m.k) (e : m.Early y d p)
    (a : m.cuts.level A = d) (g : m.cuts.level B = d)
    (f : (m.row y).Split (m.value A) p) (k : (m.row y).Split (m.value B) p')
    (ne : p ≠ p') : m.cuts.color A = m.cuts.color B :=
  crossing h prev le e.prior (earlyCut h le a) (earlyCut h le g) (f.cross_of_ne k ne)

theorem own_mono (early : m.Early y d p) (a : Mono m.cuts.color (m.group d y) c) :
    m.Tinted y d p c :=
  ⟨m.cuts.mono early.active a,.inr a⟩

theorem own_diff (h : m.Sound) (prev : m.Below d) (le : d ≤ m.k)
    (early : m.Early y d p) (z : m.PairRow y d)
    (a : Mono m.cuts.color (m.contacts y d false) (m.low.color y))
    (b : Mono m.cuts.color (m.contacts y d true) (m.low.color y)) :
    m.Tinted y d p (m.low.color y) := by
  apply own_mono early
  intro B g
  by_cases l : (m.row y).hit false (m.value B)
  · exact a _ ⟨g.1,l⟩
  by_cases r : (m.row y).hit true (m.value B)
  · exact b _ ⟨g.1,r⟩
  have s : (m.row y).Split (m.value B) .base :=
    ⟨g.2,fun i => by cases i; exact l; exact r⟩
  obtain ⟨A,eq,hit⟩ := z.witness
  have same := crossing h prev le early.prior (earlyCut h le g.1) (earlyCut h le eq)
    (s.cross hit)
  exact same.trans (a A ⟨eq,hit _⟩)

theorem own_uniform (_early : m.Early y d p) (z : m.PairRow y d)
    (f : m.Uniform y d p) : m.Tinted y d p (m.low.color y) := by
  obtain ⟨A,eq,hit⟩ := z.witness
  have sp := f _ ⟨eq,(hit false).varies⟩
  have ne : Pattern.base ≠ p := fun e => sp.2 false (e ▸ hit false)
  have same : m.group d y = m.contacts y d false := by
    funext B
    exact propext ⟨fun g => ⟨g.1,(f _ g).other ne false⟩,fun g => ⟨g.1,g.2.varies⟩⟩
  exact ⟨by rw [same,z.heads.left],.inl f⟩

theorem equal_heads (eq : m.contacts y d false = m.contacts y d true)
    (e : m.group d y B) : ∃ t, (m.row y).Split (m.value B) t := by
  apply Quad.even_choice e.2
  have same := congrFun eq B
  simp only [contacts,e.1,true_and] at same
  exact fun h => (Quad.touch _ _).mp h (Iff.of_eq same)

end Scene
end GMP.Four
