import GMP.Four.Obstruction

/-!
# A certificate kept after a repair

All balanced cuts at or before the anchor level are now constant
on each of the two new auxiliary paths. A singleton split need
not be constant on these paths.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

def Along (q : Quad V) (f : V → Bool) :=
  ∀ j, f (q.start j) = f (q.stop j)

structure Seal (m : Scene V E U Y C) (y : Y) (d : ℕ) (p : Pattern) : Prop where
  anchor : m.PairRow y d
  quiet : m.Quiet (m.row y).region d
  preserved : ∀ A, m.cuts.level A ≤ d → ¬ (m.row y).Touch (m.value A) →
    Along (m.aux y p) (m.value A)

theorem Along.of_constant {f : V → Bool} (e : ¬ Varies f (m.row y).region) (p : Pattern) :
    Along (m.aux y p) f := by
  intro j
  by_contra bad
  have z := Quad.hit.varies (q := m.aux y p) (f := f) (i := j) bad
  rw [aux,Quad.perm_region] at z
  exact e z

theorem Seal.valid (x : m.Seal y d p) : m.Permitted y p := by
  obtain ⟨A,a,g⟩ := x.anchor.witness
  have both := x.preserved _ a.le g.even
  exact .inr ⟨d,x.anchor.below,x.quiet,A,a,(g false).varies,fun j k => k (both j)⟩

variable {f : V → Bool}

theorem PairRow.same_level (a : m.PairRow y d) (n : ¬ m.Permitted y .base)
    (s : m.Early y i p) : i = d := by
  rcases (a.le s.prior).eq_or_lt with r|r
  · exact r
  obtain ⟨A,e,f⟩ := s.active
  exact (n (.inr ⟨i,r.trans a.below,s.prior,A,e,a.base r ⟨e,f⟩⟩)).elim

theorem seal_of (x : m.Excludes y f) (bad : (m.row y).Both f)
    (a : m.PairRow y d) (w : m.Permitted y p) : m.Seal y d p := by
  have n : ¬ m.Permitted y .base := forbidden x bad
  have early : m.Early y d p := by
    rcases w with ⟨rfl,g⟩|⟨i,_,s⟩
    · exact (g.none _ bad).elim
    exact a.same_level n s ▸ s
  refine ⟨a,early.prior,?_⟩
  intro A le even
  by_cases h : Varies (m.value A) (m.row y).region
  · have eq := le.eq_of_not_lt (fun b => early.prior _ b h)
    obtain ⟨r,g⟩ := Quad.even_choice h even
    have t : m.Permitted y r := .inr ⟨d,a.below,early.prior,A,eq,g⟩
    have same := (force (p' := .base) x bad w).unique (force (p' := .base) x bad t)
    subst r
    exact g.equal
  · exact Along.of_constant h p

theorem repair (h : m.Sound) (x : m.Excludes y f) (bad : (m.row y).Both f) :
    ∃ d p, (m.row y).Split f p ∧ m.Seal y d p := by
  obtain ⟨p,w⟩ := h.choose y
  obtain ⟨d,a⟩ := (h.row y).resolve_left (fun j => j.none _ bad)
  exact ⟨d,p,force (p' := .base) x bad w,seal_of x bad a w⟩

end Scene
end GMP.Four
