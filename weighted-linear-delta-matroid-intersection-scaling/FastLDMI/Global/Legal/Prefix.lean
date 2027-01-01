import FastLDMI.Global.Legal.Quota

/-! # The prefix argument applies before every next stage -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

def Safe (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (w : Window) (base : Node t m X) (h : ℕ) :=
  ∀ {x : Node t m X} {q : Bill}, E.Active A b w base x q → h + 2*q.spent ≤ E.peak

theorem Room.within (h : E.Room A b C x₀) (s : E.Neutral b x₀ base)
    (p : 0 < (E.live x₀).card) (w : Window) : E.Safe A b w base (C.height x₀) := by
  intro x q a
  have intervals : Snapshot.Periods (realization A) b (E.snap x₀) (E.snap x) [q] := by
    refine .boundary s.marks s.same (.cons a.part a.fresh ?_ a.valid.valid.certified
      a.current.normal.valid.certified.realization (.empty _))
    have e := a.current.inside.1
    rw [a.initial] at e
    exact e
  have limit : [q].length ≤ E.measure x₀ := by
    have := Quota.fuel_low 64 p
    rw [Engine.measure,List.length_singleton]
    omega
  simpa using h intervals limit a.current.normal.toGood

theorem ongoing (s : E.Dimensions) (a : E.Active A b w base x q)
    {d : Finset I} (ok : Complete A d) : q.spent ≤ E.limit base b d := by
  have st : 63*(E.snap base).live.card ≤ 64*(E.snap x).live.card := by
    have := a.current.inside.1
    rw [a.initial] at this
    exact this
  have cost := a.part.charge s.pairs a.fresh st
    a.valid.valid.certified a.current.normal.valid.certified.realization
  have drift := Snapshot.cost_drift b d (x:=E.snap base) (y:=E.snap x)
    (fun i => by have := (a.part.displacement a.fresh i).1; omega)
  have last := a.current.normal.valid.certified.full d (by rw [realization_empty]; exact ok)
  change (E.snap x).potential b ≤ (E.snap x).cost b d at last
  have card := (card_le_univ d).trans s.pairs
  unfold limit
  omega

end
end FastLDMI.Numeric.Dispatch.Engine
