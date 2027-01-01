import FastLDMI.SkewInput
import LDMI.Grid
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Integer-weight instances

The mathematical problem uses signed integers. In the cost model an input
weight occupies a single exact weight slot, initially the rational w/1. This
encoding does not inspect weights to choose a program. The skew wrapper copies
each weight slot in a charged tabulation before any optimization is performed.
-/

namespace FastLDMI
open LDMI Finset
open scoped symmDiff

abbrev IntegerInput (n x y : ℕ) (K : Type) := Instance n x y K ℤ

variable {K : Type} {n x y : ℕ}

def asRat (I : IntegerInput n x y K) : Instance n x y K ℚ :=
  ⟨I.left, I.tl, I.right, I.tr, fun i => (I.w i : ℚ)⟩

/-- Maximum input magnitude. The supremum over an empty ground set is zero. -/
def maxWeight (I : IntegerInput n x y K) : ℕ :=
  univ.sup fun i => (I.w i).natAbs

theorem weight_le (I : IntegerInput n x y K) (i : Fin n) :
    (I.w i).natAbs ≤ maxWeight I :=
  le_sup (f := fun j => (I.w j).natAbs) (mem_univ i)

theorem maxWeight_zero (I : IntegerInput 0 x y K) : maxWeight I = 0 := by
  simp [maxWeight]

abbrev Witness (n x y : ℕ) := Triple (Fin n) (Fin x) (Fin y)

def reward (I : IntegerInput n x y K) (u : Witness n x y) : ℤ :=
  ∑ i ∈ u.1, I.w i

variable [Field K]

def IsSkew (I : IntegerInput n x y K) : Prop := Skew I.left ∧ Skew I.right

/-- Explicit principal minor predicates on both sides of the public set. -/
def Common (I : IntegerInput n x y K) (u : Witness n x y) : Prop :=
  (principal I.left (u.1.disjSum u.2.1 ∆ I.tl)).det ≠ 0 ∧
  (principal I.right (u.1.disjSum u.2.2 ∆ I.tr)).det ≠ 0

/-- Success gives the public set and both witnesses. Failure is an
infeasibility result, including when the empty public set has no witnesses. -/
def IntegerSpec (I : IntegerInput n x y K) : Result n x y → Prop
  | some u => Common I u ∧ ∀ v, Common I v → reward I v ≤ reward I u
  | none => ¬ ∃ v, Common I v

omit [Field K] in
theorem asRat_value (I : IntegerInput n x y K) (u : Witness n x y) :
    (asRat I).value u = (reward I u : ℚ) := by
  simp only [Input.value, asRat, reward, Int.cast_sum]

omit [Field K] in
theorem asRat_price (I : IntegerInput n x y K) (i : Fin n) :
    (asRat I).price i = ((I.w i).natAbs : ℚ) := by
  change (if (0 : ℚ) < (I.w i : ℚ) then (I.w i : ℚ) else -(I.w i : ℚ)) = _
  by_cases h : 0 < I.w i
  · have e : (0 : ℚ) < (I.w i : ℚ) := by exact_mod_cast h
    rw [if_pos e]
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg h.le]
  · have e : ¬(0 : ℚ) < (I.w i : ℚ) := by exact_mod_cast h
    rw [if_neg e]
    have hn : I.w i ≤ 0 := le_of_not_gt h
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hn, Int.cast_neg]

theorem asRat_spec (I : IntegerInput n x y K) (p : Result n x y) :
    (asRat I).Spec p ↔ IntegerSpec I p := by
  cases p with
  | none => exact Iff.rfl
  | some u =>
    simp only [Input.Spec, IntegerSpec, asRat_value, Int.cast_le]
    rfl

theorem integer_recover [DecidableEq K] {I : IntegerInput n x y K} (h : IsSkew I)
    {p : Result n (x+1) (y+1)} (s : (Skew.augment (asRat I)).Spec p) :
    IntegerSpec I (Skew.clean p) :=
  (asRat_spec I _).mp (Skew.recover (I := asRat I) h s)

end FastLDMI
