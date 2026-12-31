import NR53.ActivityChange

/-! For an ordinary pair a change of pivot is paid by the price gap. Thus an unpaid interruption of shortening can only occur in a part of size at least three. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Activity
open Finset Classical Skew.Hubs Stages
variable {I : Type} [Fintype I] [DecidableEq I] {M : Finset I}
  {a b c : Stage I} {i j : I} {f g : I → I}
variable {p q : I → ℤ}

theorem Step.shrinking (s : Step a c) (v : Travel a c p q)
    (l : a.level i = 1) (h : a.pin i = i) (u : ¬Falling c i)
    (w : credit c q i = credit a p i) :
    c.level i ≠ 2 ∧ 3 ≤ (c.groupAt i).card := by
  obtain ⟨e,y⟩ := credit_eq w
  have m : c.level i ≠ 2 := by
    intro b
    rw [weight,weight,ite_eq_left b,ite_eq_right (show a.level i ≠ 2 by omega)] at e
    omega
  refine ⟨m,?_⟩
  by_contra! t
  have r := s.small_equal m (by omega) e
  have k : a.pin i ≠ c.pin i := fun b => u (.inr ⟨v.live i m r l,b.symm.trans h⟩)
  apply v.tied m (by omega) r k
  exact y.mp ⟨by omega,by rw [r];omega,c.pin i,by rw [r];exact c.center i,
    (v.swap _ m r k).1⟩

theorem Step.expanding (s : Step a c) (d : Stage.Stays a b) (v : b.Joins c)
    (l : a.level i = 2) (h : a.pin i ≠ i) (u : ¬Falling c i)
    (w : credit c q i = credit a p i) :
    c.pin i = i ∧ 3 ≤ (a.groupAt i).card := by
  have y := s.grows _ l
  have m := (credit_eq w).1
  rw [weight,weight,ite_eq_left l,ite_eq_left y] at m
  have t : c.pin i = i := by
    by_contra r
    exact u (.inl ⟨y,r⟩)
  refine ⟨t,?_⟩
  by_contra! k
  have e : a.groupAt i = c.groupAt i := eq_of_subset_of_card_le (s.larger l) (by omega)
  exact h ((d _ l).1.symm.trans ((Stage.same_pivot d v l e i (c.origin i)).trans t))

end NR53.Activity
