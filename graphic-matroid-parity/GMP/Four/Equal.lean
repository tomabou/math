import GMP.Four.OwnLevel

/-!
# When the two head supports are equal
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem own_equal (h : m.Sound) (prev : m.Below d) (le : d ≤ m.k)
    (early : m.Early y d p) (z : m.PairRow y d)
    (eq : m.contacts y d false = m.contacts y d true) :
    m.Tinted y d p (m.low.color y) := by
  by_cases un : m.Uniform y d p
  · exact own_uniform early z un
  unfold Uniform at un
  push Not at un
  obtain ⟨B,f,not⟩ := un
  obtain ⟨r,hr⟩ := equal_heads eq f
  obtain ⟨A,a,s⟩ := early.chosen
  have ne : p ≠ r := fun k => not (k.symm ▸ hr)
  have same := split_same h prev le early a f.1 s hr ne
  have all : Mono m.cuts.color (m.group d y) (m.cuts.color A) := by
    intro D g
    obtain ⟨t,w⟩ := equal_heads eq g
    by_cases e : t = p
    · subst t
      exact (split_same h prev le early g.1 f.1 w hr ne).trans same.symm
    · exact (split_same h prev le early a g.1 s w (Ne.symm e)).symm
  have c := z.heads.common (fun x hit _ => all x ⟨hit.1,hit.2.varies⟩)
  rw [c]
  exact own_mono early all

theorem own (h : m.Sound) (prev : m.Below d) (early : m.Early y d p)
    (z : m.PairRow y d) : m.Tinted y d p (m.low.color y) := by
  have le := z.below.le.trans (h.range _)
  rcases z.heads.shared with eq|⟨l,r⟩
  · exact own_equal h prev le early z eq
  exact own_diff h prev le early z l r

end Scene
end GMP.Four
