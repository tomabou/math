import NR15.Root.HighFour

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Range
variable {F : Type} [Field F] [DecidableEq F] {r e p : ℕ}
  {D : Prices r e} {w : Fin p → ℤ} {A : Mat F r p} {i : Fin p} {x y z o a b : Fin r}

structure Far (A : Mat F r p) (D : Prices r e) (i : Fin p) (o a : Fin r) : Prop where
  live : ∀ x, ActiveRow A i x → ActiveRow A i a
  best : ∀ x, ActiveRow A i x → diameter D o x ≤ diameter D o a

theorem sweep (u : D.Nested) (v : Far A D i o a) (s : Far A D i a b)
    (j : ActiveRow A i x) (k : ActiveRow A i y) : diameter D x y ≤ diameter D a b := by
  have l := four u x y a o
  rw [comm D a o,comm D x a,comm D y o,comm D x o,comm D y a] at l
  have := v.best _ j
  have := v.best _ k
  have := s.best _ j
  have := s.best _ k
  omega

theorem independent (f : ActiveRow A i b) (u : minor2 A i a b = 0)
    (t : minor2 A i a y ≠ 0) : minor2 A i b y ≠ 0 := by
  intro h
  apply t
  unfold minor2 at *
  rcases f with f|f
  · apply mul_left_cancel₀ f; rw [mul_zero]
    linear_combination A a (i,false)*h + A y (i,false)*u
  apply mul_left_cancel₀ f; rw [mul_zero]
  linear_combination A a (i,true)*h + A y (i,true)*u

def pay (D : Prices r e) (w : Fin p → ℤ) (i : Fin p) (a b : Fin r) (l : Bool) :=
  let d := max (w i) (diameter D a b)
  if l then 2*w i-d else d

theorem parallel (h : Weak A w D) (f : ActiveRow A i b) (z : w i < diameter D a b)
    (t : minor2 A i a y ≠ 0) :
    diameter D a y ≤ w i ∧ diameter D b y ≤ w i := by
  have l : minor2 A i a b = 0 := by
    by_contra u
    exact z.not_ge (h.localBound i a b u)
  exact ⟨h.localBound _ _ _ t,h.localBound _ _ _ (independent f l t)⟩

theorem bound (u : D.Nested) (h : Weak A w D) (v : Far A D i o a) (s : Far A D i a b)
    (l m : Bool) (j : ActiveRow A i x) (k : ActiveRow A i y)
    (f : l = true → minor2 A i a x ≠ 0) (g : m = true → minor2 A i a y ≠ 0) :
    2*diameter D x y ≤ pay D w i a b l + pay D w i a b m := by
  have t := sweep u v s j k
  rcases le_or_gt (diameter D a b) (w i) with r|z
  · unfold pay
    simp only [max_eq_left r]
    split_ifs <;> omega
  have e := four u x y a b
  rw [comm D x a,comm D y b,comm D x b,comm D y a] at e
  have j₁ := s.best _ j
  have k₁ := s.best _ k
  have j₂ := sweep u v s (s.live _ j) j
  have k₂ := sweep u v s (s.live _ k) k
  have F : l = true → diameter D a x ≤ w i ∧ diameter D b x ≤ w i :=
    fun c => parallel h (s.live _ j) z (f c)
  have G : m = true → diameter D a y ≤ w i ∧ diameter D b y ≤ w i :=
    fun c => parallel h (s.live _ j) z (g c)
  unfold pay
  simp only [max_eq_right z.le]
  split_ifs with r q q
  · have := F r; have := G q; omega
  · have := F r; omega
  · have := G q; omega
  · omega

end Range
end NR15.Root.High
