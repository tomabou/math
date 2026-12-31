import NR53.ReservePublishCost

/-! Earliest nonempty parent record, with the source strictly before the first post. Both the time key and the identifier are ordinary scalar indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Recall
open Finset Matrix Skew Skew.Hubs Skew.Hubs.Delayed Skew.Hubs.Guide Classical
variable {F X : Type} [Field F] [DecidableEq F] {J : Type*} {T : J → ℝ}
  {n m k i j s t l : ℕ}

abbrev Label := ℕ × ℕ
def none : Label := (0,0)
def origin : Label := (1,1)
def slot (t j : ℕ) : Label := (2*t+2,j+2)
def sooner (u v : Label) :=
  if u.1 = 0 then v else if v.1 = 0 then u else if v.1 < u.1 then v else u

def MinOf (P : Label → Prop) (u : Label) :=
  (u = none ∧ ∀ v, ¬P v) ∨ (P u ∧ 0 < u.1 ∧ ∀ v, P v → u.1 ≤ v.1)

variable {P Q : Label → Prop} {u v : Label}

theorem MinOf.transfer (h : MinOf P u) (e : ∀ v, P v ↔ Q v) : MinOf Q u := by
  rwa [← funext (fun v => propext (e v))]

theorem MinOf.split (h : MinOf P u) (e : MinOf Q v) :
    MinOf (fun a => P a ∨ Q a) (sooner u v) := by
  unfold MinOf at *
  rcases h with ⟨rfl,h⟩|⟨h,a,p⟩
  · simpa [sooner,none,h] using e
  rcases e with ⟨rfl,e⟩|⟨e,b,q⟩
  · simpa [MinOf,sooner,none,e,a.ne'] using (show MinOf P u from .inr ⟨h,a,p⟩)
  rw [sooner,ite_eq_right a.ne',ite_eq_right b.ne']
  split
  next d =>
    refine .inr ⟨.inr e,b,?_⟩
    rintro t (r|r)
    · exact d.le.trans (p t r)
    exact q t r
  next d =>
    refine .inr ⟨.inl h,a,?_⟩
    rintro t (r|r)
    · exact p t r
    exact (le_of_not_gt d).trans (q t r)

theorem fixed_sooner {f g : X → Label} (a : Fixed F f) (b : Fixed F g) :
    Fixed F (fun x => sooner (f x) (g x)) :=
  .by_test (a.fst.eq (.num 0)) b (.by_test (b.fst.eq (.num 0)) a
    (.by_test (b.fst.lt a.fst) b a))

end NR53.Reserve.Recall
