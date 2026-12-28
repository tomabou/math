import GMP.Four.HeadColor

/-!
# The color of the first set of distinctions
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem before_tint (h : m.Sound) (prev : m.Below (m.low.level y))
    (early : m.Early y d p) (a : m.PairRow y i) (lt : d < i) :
    m.Tinted y d p (m.low.color y) := by
  obtain ⟨A,fa,s⟩ := early.chosen
  have eq := s.unique (a.base lt ⟨fa,s.1⟩)
  subst p
  have all : m.Uniform y d .base := fun _ g => a.base lt g
  have tint : m.Tinted y d .base (m.cuts.name d (m.group d y)) := ⟨rfl,.inl all⟩
  refine ⟨Eq.symm ?_,.inl all⟩
  apply a.heads.common
  intro B u v
  have fb := u.1
  have small := a.below
  have bound := h.range y
  apply before_color (A := B) h prev early tint (by omega) (by omega)
    (by unfold length; omega)
  · exact fun w => (h.lower w).trans (fb.trans_lt small)
  · intro j
    cases j
    · exact u.2
    · exact v.2

theorem tint (h : m.Sound) (prev : m.Below (m.low.level y)) (early : m.Early y d p)
    (n : ¬ m.Trivial y) : m.Tinted y d p (m.low.color y) := by
  obtain ⟨i,a⟩ := (h.row y).resolve_left n
  rcases (a.le early.prior).eq_or_lt with rfl|lt
  · exact own h (prev.le a.below.le) early a
  exact before_tint h prev early a lt

end Scene
end GMP.Four
