import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The comparisons in B12 need only two-coordinate determinants. The
small identities below avoid polynomial extensions and are valid in
characteristic two.
-/

namespace FastLDMI.Blocking.Root

variable {K : Type} [Field K] {a b c : K × K}

def cross (a b : K × K) := a.1*b.2 - a.2*b.1

@[simp] theorem cross_self (a : K × K) : cross a a = 0 := by
  simp [cross,mul_comm]

@[simp] theorem cross_zero (a : K × K) : cross a 0 = 0 := by simp [cross]
@[simp] theorem zero_cross (a : K × K) : cross 0 a = 0 := by simp [cross]

theorem cross_rev (a b : K × K) : cross a b = -cross b a := by
  unfold cross
  ring

theorem cross_swap : cross a b ≠ 0 → cross b a ≠ 0 := by
  rw [cross_rev,neg_ne_zero]
  exact id

theorem cross_left (h : cross a b ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (zero_cross _)

theorem cross_right (h : cross a b ≠ 0) : b ≠ 0 := cross_left (cross_swap h)

/-- Collinearity is transitive at a nonzero middle pair. -/
theorem cross_trans (hb : b ≠ 0) (h : cross a b = 0) (g : cross b c = 0) :
    cross a c = 0 := by
  unfold cross at *
  by_cases e : b.1 = 0
  · have hn : b.2 ≠ 0 := fun k => hb (Prod.ext e k)
    apply mul_left_cancel₀ hn
    rw [mul_zero]
    linear_combination c.2*h + a.2*g
  · apply mul_left_cancel₀ e
    rw [mul_zero]
    linear_combination c.1*h + a.1*g

theorem cross_split (h : cross a c ≠ 0) (hb : b ≠ 0) :
    cross a b ≠ 0 ∨ cross b c ≠ 0 := by
  by_contra! bad
  exact h (cross_trans hb bad.1 bad.2)

def pairAt {X Y : Type} (A : X → Y → K) (p q : Y) (i : X) : K × K := (A i p,A i q)

def minor {X Y : Type} (A : X → Y → K) (e f : X) (p q : Y) :=
  cross (pairAt A p q e) (pairAt A p q f)

variable {X Y : Type} {A : X → Y → K} {e f : X} {p q : Y}

theorem minor_transpose (A : X → Y → K) (e f : X) (p q : Y) :
    minor A e f p q = minor (fun j i => A i j) p q e f := by
  simp only [minor,cross,pairAt,mul_comm]

theorem minor_flip (A : X → Y → K) (e f : X) (p q : Y) :
    minor A e f p q = -minor A e f q p := by
  simp only [minor,cross,pairAt]
  ring

theorem minor_swap (h : minor A e f p q ≠ 0) : minor A e f q p ≠ 0 := by
  rw [minor_flip,neg_ne_zero]
  exact h

theorem minor_col (h : minor A e f p q ≠ 0) : A e p ≠ 0 ∨ A f p ≠ 0 := by
  by_contra! bad
  simp [minor,cross,pairAt,bad.1,bad.2] at h

@[simp] theorem minor_eq (A : X → Y → K) (e f : X) (p : Y) : minor A e f p p = 0 := by
  simp [minor,cross,pairAt]

end FastLDMI.Blocking.Root
