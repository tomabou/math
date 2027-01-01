import FastLDMI.Audit.DigitSteps.Boundary

/-! # Transport of the global guarantee to the operation log -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3000
set_option maxHeartbeats 850000


/-- Same constant and execution clock, with a signed integer input table
pinned down by the parity reduction and the primitive scaling log exposed. -/
def StepBound (P : Program) (ε A : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
    (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
    letI := test.equality
    ∃ c : Costs n x y, (∀ i, values (problem J) i = (c i : ℚ)) ∧
      ValidInput (matrix (problem J)) c (1 + dim n x y * maxWeight J) ∧
      (∀ s t, P.Physical test J s t ↔ P.stepped test J c s t) ∧
      (∃! o : LDMI.Result n x y × ℕ, P.stepped test J c o.1 o.2) ∧
      ∀ s t, P.stepped test J c s t →
        IntegerSpec J s ∧ (t:ℝ) ≤ A * (inputSize n x y:ℝ)^(5/2+ε) *
          Real.log (2 + (maxWeight J:ℝ))

/-- The premise is exactly the all-input guarantee of the main theorem
after fixing the program and coefficient. -/
theorem with_steps {P : Program} {ε A : ℝ}
    (g : ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
        (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
        (∃! o : LDMI.Result n x y × ℕ, P.Physical test J o.1 o.2) ∧
          ∀ s t, P.Physical test J s t →
            IntegerSpec J s ∧ (t:ℝ) ≤ A * (inputSize n x y:ℝ)^(5/2+ε) *
              Real.log (2 + (maxWeight J:ℝ))) :
    P.StepBound ε A := by
  intro K _ z test n x y J h
  letI := test.equality
  obtain ⟨c,e,v,r⟩ := P.weight_steps test J h
  obtain ⟨⟨o,a,u⟩,b⟩ := g K z test n x y J h
  exact ⟨c,e,v,r,⟨o,(r _ _).mp a,fun j e => u j ((r _ _).mpr e)⟩,
    fun s t e => b s t ((r _ _).mpr e)⟩

theorem PhysicallyOptimizes.with_steps {P : Program} {ε : ℝ}
    (g : P.PhysicallyOptimizes ε) : ∃ A : ℝ, 0 < A ∧ P.StepBound ε A := by
  obtain ⟨A,p,r⟩ := g
  exact ⟨A,p,Program.with_steps r⟩

end
end FastLDMI.Global.Program
