import FastLDMI.Audit.Signed.Motion
import FastLDMI.Pulse.Core
import FastLDMI.Window.Cruise.Timetable
import FastLDMI.Window.Warm.Events

/-!
# Scalar values at price comparisons

The contact predicates are the scalar subexpressions used by
`TS2.Probe.query` and `TS2.Transfer.price`, after the two indices have
been obtained and before the branch on the Boolean. Their ticks count
the two array reads and all internal binds. The calling instructions
separately account for the index computations and branch.
-/

open LDMI Sum
namespace FastLDMI.Audit.Signed
open Gliding

variable {V : Type} {M : ℤ} {q : V → ℤ}

def negative (q : V → ℤ) (i j : V) := do
  let s ← Pulse.read q i
  let t ← Pulse.read q j
  let n ← Pulse.intNeg s
  Pulse.intEq n t

def zeroSum (q : V → ℤ) (i j : V) := do
  let s ← Pulse.read q i
  let t ← Pulse.read q j
  let z ← Pulse.intAdd s t
  Pulse.intEq z 0

theorem contacts (h : Box q M) (i j : V) :
    (negative q i j).time = 14 ∧ (zeroSum q i j).time = 15 ∧
      (negative q i j).val = (zeroSum q i j).val ∧
      ((zeroSum q i j).val ↔ q i + q j = 0) ∧
      |(Pulse.intNeg (q i)).val| ≤ M ∧ |(Pulse.intAdd (q i) (q j)).val| ≤ 2*M := by
  refine ⟨rfl,rfl,?_,decide_eq_true_iff,?_,?_⟩
  · change decide (-q i = q j) = decide (q i + q j = 0)
    simp only [decide_eq_decide]
    omega
  · change |-q i| ≤ M
    rw [abs_neg]
    exact h i
  rw [two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h i) (h j))

theorem cruise (h : Box q M) (m : V → V) (i : V) (l : ℤ) :
    |Cruise.delay m q i| ≤ 2*M ∧ 2*l = l+l ∧ |q i+2*l| ≤ M+2*|l| := by
  rw [two_mul M,two_mul l,two_mul |l|]
  refine ⟨(abs_sub _ _).trans (add_le_add (h i) (h (m i))),rfl,?_⟩
  exact (abs_add_le _ _).trans (add_le_add (h i) (abs_add_le _ _))

theorem key (z : Gliding.Trace V) (k : V → ℕ) (i : Gliding.Signed V) :
    0 ≤ event z k i ∧ event z k i ≤
      2 * (max (z.stamp (i.elim id id)) (k (i.elim id id)) : ℤ) + 1 := by
  rcases i with i|i <;> simp only [event,Sum.elim_inl,Sum.elim_inr,id_eq] <;> omega

end FastLDMI.Audit.Signed
