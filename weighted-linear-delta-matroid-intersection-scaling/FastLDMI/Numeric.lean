import FastLDMI.Numeric.Dispatch.Payment

/-!
# Main correctness and cost theorems for a numerical digit

The driver has a fixed execution relation Digit. The physical calls use
one graph for both output and running time. The first theorem controls
the numerical clock and the combinatorial volume given only correctness of
those calls. The second theorem adds amortized bounds on the same calls and
controls the entire clock.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling

variable {I K X : Type} {t m : ℕ} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {x : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {u f α : ℕ}

/-- The result of a numerical digit includes the physical exit state
so the next digit can reuse the current prices and realized support. -/
structure FinishedDigit (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (y : Node t m X) : Prop where
  normal : E.Normal y A b
  done : E.live y = ∅
  marks : ∀ i, BoundedMark (Scaling.quota E.n) ((E.face y).marks i).z
  minimum : Minimum (Complete A) (marked b (fun i => ((E.face y).marks i).z))
    (E.face y).origin

def Reset (E : Engine t m I K X) (x : Node t m X) :=
  ∀ i, ((E.face x).marks i).z = (Scaling.base (Scaling.quota E.n) : ℤ)

theorem System.accounted (s : E.System A b) (ok : E.Good x A b)
    (start : E.Reset x) (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x) :
    ∃ y a ps, (∀ z c, E.Digit x z c ↔ z = y ∧ c = a) ∧ E.Record A b x y a ps ∧
      E.FinishedDigit A b y ∧ ps.length ≤ Scaling.quota E.n ∧
      spend ps ≤ budget E.n (Scaling.quota E.n) ∧
      whole E.n E.data.M u ps ≤ volume E.n f * E.n ∧
      a.basic ≤ 190000 * volume E.n f * E.n^2 * E.data.M := by
  obtain ⟨y,a,ps,h⟩ := s.total ok
  obtain ⟨hz,opt⟩ := h.final s start
  refine ⟨y,a,ps,?_,h,⟨h.last.1,h.last.2,hz,opt⟩,h.quota s,h.spent s cmp,
    h.bound s rate cmp,h.basic_bound s rate cmp⟩
  intro z c
  exact ⟨fun g => g.unique s.logic.deterministic h.digit,by
    rintro ⟨rfl,rfl⟩
    exact h.digit⟩

theorem System.solve (s : E.System A b) (ok : E.Good x A b)
    (start : E.Reset x) (rate : Rate E.data.M E.Q u f) (cmp : E.Comparator A b x)
    (pay : E.Payment A b x u (α*E.n*E.data.M)) :
    ∃ y a, (∀ z c, E.Digit x z c ↔ z = y ∧ c = a) ∧ E.FinishedDigit A b y ∧
      a.total ≤ digitCost E.n E.data.M f α := by
  obtain ⟨y,a,ps,h,r,d,_⟩ := s.accounted ok start rate cmp
  exact ⟨y,a,h,d,r.clock s rate cmp pay⟩

end FastLDMI.Numeric.Dispatch.Engine
