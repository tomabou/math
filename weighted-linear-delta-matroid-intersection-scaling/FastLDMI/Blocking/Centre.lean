import FastLDMI.Blocking.Travel

/-!
The even centre and a fixed matching (the odd centre) can both be
represented by an alternating matrix. For a matching matrix the update
changes only rows and columns of the chosen edge.
-/

namespace FastLDMI.Blocking.Root
open MM

variable {K X : Type} [Field K] {A : X → X → K} {e f : X} {n : ℕ} {s : Shape n}

structure Skew (A : X → X → K) : Prop where
  diag : ∀ i, A i i = 0
  flip : ∀ i j, A i j = -A j i

namespace Skew

theorem det (a : Skew A) (h : A e f ≠ 0) : minor A e f e f ≠ 0 := by
  simp only [minor,cross,pairAt,a.diag,a.flip f e]
  simpa using mul_ne_zero h h

theorem row (a : Skew A) (h : A e f ≠ 0) (u v : X) :
    reduce A e f e f u v * A e f =
      A u v * A e f - A u f * A e v + A u e * A f v := by
  have t := reduce_mul (a.det h) u v
  simp only [minor,cross,pairAt,a.diag,a.flip f e] at t
  apply mul_right_cancel₀ h
  linear_combination t

theorem next (a : Skew A) (h : A e f ≠ 0) : Skew (reduce A e f e f) := by
  constructor
  · intro i
    apply mul_right_cancel₀ h
    rw [a.row h,zero_mul,a.diag,a.flip e i,a.flip f i]
    ring
  · intro i j
    apply mul_right_cancel₀ h
    rw [neg_mul,a.row h,a.row h,a.flip i j,a.flip e i,a.flip e j,a.flip f i,a.flip f j]
    ring

def Matching (A : X → X → K) : Prop :=
  ∀ ⦃u v w⦄, A u v ≠ 0 → A u w ≠ 0 → v = w

theorem fixed (a : Skew A) (h : A e f ≠ 0) (g : Matching A) {u : X}
    (he : u ≠ e) (hf : u ≠ f) (v : X) : reduce A e f e f u v = A u v := by
  have rev {x y} (p : A x y ≠ 0) : A y x ≠ 0 := by rw [a.flip y x,neg_ne_zero]; exact p
  exact reduce_untouched (not_ne_iff.mp fun p => hf (g (rev p) h))
    (not_ne_iff.mp fun p => he (g (rev p) (rev h))) v

theorem fixed_next (a : Skew A) (h : A e f ≠ 0) (g : Matching A) :
    Matching (reduce A e f e f) := by
  intro u v w x y
  have he : u ≠ e := by rintro rfl; exact x (reduce_e (a.det h) _)
  have hf : u ≠ f := by rintro rfl; exact x (reduce_f (a.det h) _)
  rw [a.fixed h g he hf] at x y
  exact g x y

end Skew

abbrev Board (K : Type) {n : ℕ} (s : Shape n) := Web K s × Mat K n n
abbrev Move {n : ℕ} (s : Shape n) := Duo n × s.Path

namespace Shape

def Can (K : Type) [Field K] (s : Shape n) (w : Board K s) (z : Move s) : Prop :=
  s.Route K w.1 z.1 z.2 ∧ w.2 z.1.1 z.1.2 ≠ 0

def play (K : Type) [Field K] (s : Shape n) (w : Board K s) (z : Move s) : Board K s :=
  (s.strip K w.1 z.1 z.2,reduce w.2 z.1.1 z.1.2 z.1.1 z.1.2)

def Finished (K : Type) [Field K] (s : Shape n) (w : Board K s) : Prop :=
  ∀ z, ¬ s.Can K w z

theorem finished_iff {w : Board K s} :
    s.Finished K w ↔ ∀ x, Passed (s.flow K w.1) w.2 x := by
  constructor
  · intro h x y link
    obtain ⟨a,route⟩ := (route_iff (u := (x,y))).mpr link
    exact not_ne_iff.mp fun nz => h ((x,y),a) ⟨route,nz⟩
  · intro h z can
    exact can.2 (h _ (route_iff.mp ⟨z.2,can.1⟩))

end Shape
end FastLDMI.Blocking.Root
