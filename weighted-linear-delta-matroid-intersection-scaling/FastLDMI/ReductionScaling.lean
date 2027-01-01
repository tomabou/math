import FastLDMI.ReductionD25
import FastLDMI.Core.Entry

/-!
# Reduction to a digit solver

The outer programs, the scaling loop and interpretation of the final mask
are fixed. This composition theorem keeps its two inner routine parameters
explicit. Its quantitative premise concerns one digit, including the cost of
constructing and committing that digit.
-/

namespace FastLDMI.Reduction.Physical
open Scaling
open LDMI (inputSize Alt)
open Finset

set_option synthInstance.maxSize 1600
set_option maxHeartbeats 1500000

abbrev Solver (n x y : ℕ) (K S : Type) :=
  Routines (X n x y K) (Answer (labels n x y) S) (labels n x y)

variable {n x y W cap : ℕ} {K S : Type} [Field K]
variable {p : Solver n x y K S} {A : X n x y K}

def driverCost (d W cap : ℕ) : ℕ :=
  (horizon d W+1) * (cap+1024*d) + 2

/-- Invariant needed of the digit routines on one fixed matrix. -/
def Handles (p : Solver n x y K S) (A : X n x y K) (cap : ℕ) : Prop :=
  ∃ inv : Costs n x y → Answer (labels n x y) S → Prop,
    DigitLaw p A (Driver.reset (dim n x y)) inv cap ∧
    ∀ b s, inv b s → ∃ z, (∀ i, BoundedMark (quota (dim n x y)) (z i)) ∧
      Minimum (Complete A) (marked b z) (support s.1)

theorem solves_of_digits (det : p.Deterministic) (law : Handles p A cap)
    {c : Costs n x y} (hc : ∀ i, (c i).natAbs ≤ sourceBound (dim n x y) W) :
    Solves (Driver.optimize p) A c (driverCost (dim n x y) W cap) := by
  obtain ⟨inv,h,final⟩ := law
  obtain ⟨b,t,run,opt,limit⟩ := Driver.optimize_spec det h final
    (dim_pos n x y) (labels_le n x y) c hc
  constructor
  · refine ⟨(b,t),(run b t).mpr ⟨rfl,rfl⟩,?_⟩
    rintro ⟨a,s⟩ ha
    obtain ⟨e,f⟩ := (run a s).mp ha
    exact Prod.ext e f
  · intro a s ha
    obtain ⟨rfl,rfl⟩ := (run a s).mp ha
    exact ⟨opt,limit⟩

variable [DecidableEq K]

theorem isolated (P : Parity n x y K) : First.isolated (matrix P) := fun _ _ => rfl

def scaled (p : Solver n x y K S) := stage (Driver.optimize p)

theorem from_digits (det : p.Deterministic)
    (laws : ∀ A : X n x y K, Alt A → Complete A univ → First.isolated A → Handles p A cap)
    {J : IntegerInput n x y K} (hj : IsSkew J) :
    Correct (scaled p) J
      (driverCost (dim n x y) (maxWeight J) cap + totalCost * inputSize n x y ^ 2) := by
  apply transfer hj
  intro M c h
  exact solves_of_digits det (laws M h.alternating h.all h.zeroBlock) h.bounded

end FastLDMI.Reduction.Physical
