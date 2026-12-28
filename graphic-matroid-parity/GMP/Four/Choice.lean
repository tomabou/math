import GMP.Four.First

/-!
# Existence of an early pairing

This is a mathematical choice used for the analysis. The algorithm
does not search the levels to make this choice.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem PairRow.witness (e : m.PairRow y i) :
    ∃ A, m.cuts.level A = i ∧ (m.row y).Both (m.value A) := by
  obtain ⟨A,a,b⟩ := e.heads.both
  exact ⟨A,a.1,fun j => by cases j; exact a.2; exact b.2⟩

theorem PairRow.le (e : m.PairRow y i) (x : m.Quiet (m.row y).region d) : d ≤ i := by
  obtain ⟨A,a,b⟩ := e.witness
  exact le_of_not_gt fun hi => x A (a.trans_lt hi) (b false).varies

theorem PairRow.base (e : m.PairRow y i) (h : d < i) (a : m.group d y A) :
    (m.row y).Split (m.value A) .base :=
  ⟨a.2,e.before A (a.1.trans_lt h)⟩

theorem PairRow.early (e : m.PairRow y i) : ∃ d < m.low.level y, ∃ p, m.Early y d p := by
  classical
  obtain ⟨A,a,b⟩ := e.witness
  have h : ∃ d, Has (m.group d y) := ⟨i,A,a,(b false).varies⟩
  let d := Nat.find h
  have q : m.Quiet (m.row y).region d := by
    intro u lt bad
    exact Nat.find_min h lt ⟨u,rfl,bad⟩
  have le := e.le q
  refine ⟨d,le.trans_lt e.below,?_⟩
  rcases le.eq_or_lt with eq|lt
  · obtain ⟨p,z⟩ := b.choose
    exact ⟨p,q,A,a.trans eq.symm,z⟩
  · obtain ⟨D,f⟩ := Nat.find_spec h
    exact ⟨.base,q,D,f.1,e.base lt f⟩

def Permitted (m : Scene V E U Y C) (y : Y) (p : Pattern) :=
  (p = .base ∧ m.Trivial y) ∨ ∃ d < m.low.level y, m.Early y d p

theorem Sound.choose (h : m.Sound) (y : Y) : ∃ p, m.Permitted y p := by
  rcases h.row y with trivial|⟨i,e⟩
  · exact ⟨.base,.inl ⟨rfl,trivial⟩⟩
  obtain ⟨d,lt,p,w⟩ := e.early
  exact ⟨p,.inr ⟨d,lt,w⟩⟩

theorem Trivial.none (h : m.Trivial y) (f : V → Bool) : ¬ (m.row y).Both f := by
  obtain ⟨j,e⟩ := h
  exact fun k => k j (congrArg f e)

end Scene
end GMP.Four
