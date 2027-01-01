import FastLDMI.Numeric.Dispatch.Basic

/-!
# Numerical operation count per completed digit

The terminal tests, first normalization and opening and closing of each
period are included. The remaining estimate is on the number of cycles,
one per stage and one per observation period.
-/

open Finset LDMI

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine

variable {I K X : Type} {t m : ℕ} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {x y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window} {r : Route m} {a : Clock}
    {es : List Event} {p : Panel} {ps : List Panel}

theorem System.tick_bound (s : E.System A b) : E.tick ≤ 19000*E.n^2 := by
  have := Prog.budget_bound s.positive s.terms s.storage
  have pos := s.positive
  have sq : E.n ≤ E.n^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_left E.n pos
  unfold tick
  omega

theorem Book.basic (p : E.Book A b w x y r a es) :
    a.basic ≤ es.length * (10*E.tick) := by
  have := E.tick_low
  induction p with
  | stop _ h _ _ _ =>
    have := h.basic
    simp [Clock.fields]
    omega
  | next _ h _ _ ih =>
    have := h.basic
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,Clock.add_basic,Clock.fields]
    omega

theorem Segment.basic (h : E.Segment A b x y a p) :
    (E.checks x).basic + a.basic ≤ (p.events.length + 1) * (10*E.tick) := by
  have := E.basic_checks x
  cases h with
  | run _ _ go _ _ _ _ _ _ book finish _ _ =>
    have := go.basic
    have := book.basic
    have := finish.basic
    simp only [Clock.add_basic,Nat.add_mul,Nat.one_mul]
    omega

theorem Journey.basic (h : E.Journey A b x y a ps) :
    a.basic ≤ cycles ps * (10*E.tick) + E.tick := by
  induction h with
  | done x _ _ => simpa [cycles] using E.basic_checks x
  | more p _ ih =>
    have := p.basic
    unfold cycles at *
    simp only [Clock.add_basic,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul] at this ⊢
    omega

theorem Record.basic (h : E.Record A b x y a ps) (s : E.System A b) :
    a.basic ≤ (cycles ps + 1) * (190000*E.n^2) := by
  have b : 10*E.tick ≤ 190000*E.n^2 := by have := s.tick_bound; omega
  refine le_trans ?_ (Nat.mul_le_mul_left _ b)
  cases h with
  | go align _ j =>
    have := align.basic
    have := j.basic
    rw [Clock.add_basic,Nat.add_mul,Nat.one_mul]
    omega

end FastLDMI.Numeric.Dispatch.Engine
