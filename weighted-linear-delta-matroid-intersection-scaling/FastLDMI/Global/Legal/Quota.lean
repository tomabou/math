import FastLDMI.Global.Legal.Close

/-! # A prefix budget independent of the existence of a completed execution -/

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

theorem Dimensions.measure (s : E.Dimensions) (x : Node t m X) :
    E.measure x ≤ Scaling.quota E.n := by
  have ht := (card_le_univ (E.live x)).trans (by simpa using s.terms : Fintype.card (Fin t) ≤ E.n)
  have hv := (card_le_univ x.tree.verts).trans
    (by simpa using s.storage : Fintype.card (Fin m) ≤ 2*E.n)
  have hr := Zone.rank_le E.data.M ht
  have b := Quota.fuel_high (by decide : 0 < 64) (E.live x).card
  have c := Quota.fuel_high (by decide : 0 < 16) x.tree.verts.card
  have d := Quota.log_mono ht
  have e := Quota.log_mono hv
  rw [Nat.log2_two_mul s.positive.ne'] at e
  unfold Engine.measure Scaling.quota
  unfold bits at *
  omega

/-- Sufficient room for any valid prefix of the remaining run. The list
of intervals is a proof device and does not enter the computation. -/
def Room (E : Engine t m I K X) (A : Mat (Axes (Fin t) I) K)
    (b : I → ℤ) (C : Dynamic.Cache t m X) (x : Node t m X) :=
  ∀ {y : Node t m X} {xs : List Bill},
    Snapshot.Periods (realization A) b (E.snap x) (E.snap y) xs →
    xs.length ≤ E.measure x → E.Good y A b →
      C.height x + 2*(xs.map Bill.spent).sum ≤ E.peak

theorem Room.current (h : E.Room A b C x) (g : E.Good x A b) : C.height x ≤ E.peak := by
  simpa using h (.empty _) (Nat.zero_le _) g

theorem Room.next (h : E.Room A b C x) (step : E.Segment A b x y a p)
    (height : C.height y ≤ C.height x + 2*p.charge.spent) :
    E.Room A b C y := by
  intro v xs xsOK len ok
  have l := step.decreases
  have j := h (step.periods xsOK) (by rw [List.length_cons]; omega) ok
  rw [List.map_cons,List.sum_cons] at j
  omega

theorem Dimensions.initial (s : E.Dimensions) (cmp : E.Comparator A b x₀)
    (e : E.snap x = E.snap x₀) (z : C.height x = 0) : E.Room A b C x := by
  intro y xs h l g
  rw [e] at h
  have a := h.Z1 s.pairs (l.trans (s.measure x)) g.valid.certified
    (by rw [realization_empty]; exact cmp)
  rw [z,Nat.zero_add]
  exact Nat.mul_le_mul_left _ a

end
end FastLDMI.Numeric.Dispatch.Engine
