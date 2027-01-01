import FastLDMI.Global.Spiral.Main

/-! # The integer problem, with both root routines as parameters -/

open LDMI LDMI.Check
namespace FastLDMI
open Global Global.Finder

/-- A single program works uniformly over all fields, all three dimensions
and all integer weights. Its execution includes the cost of setup and
produces both the answer and the exact time. -/
theorem integer_five_halves_of (t : Tied.Compiled) (r : Compressed.Available)
    {ε : ℝ} (h : 0 < ε) :
    ∃ p : Spiral.System, ∃ A : ℝ, 0 < A ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, p.program.Physical test J o.1 o.2) ∧
        ∀ s t, p.program.Physical test J s t →
          IntegerSpec J s ∧ (t:ℝ) ≤ A * (inputSize n x y:ℝ)^(5/2+ε) *
            Real.log (2 + (maxWeight J:ℝ)) :=
  Spiral.exists_program t r h

/-- A version retaining the program constructors for both kinds of root
search. All remaining analytic parameters enter only the proof. -/
theorem integer_five_halves_for {T : Tied.Compiler → Prop} {R : Compressed.Catalog → Prop}
    (t : Tied.Supplies T) (r : Compressed.Supplies R)
    {ε : ℝ} (h : 0 < ε) :
    ∃ p : Spiral.System, T p.plan.tied ∧ R p.plan.ordinary ∧ ∃ A : ℝ, 0 < A ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, p.program.Physical test J o.1 o.2) ∧
        ∀ s t, p.program.Physical test J s t →
          IntegerSpec J s ∧ (t:ℝ) ≤ A * (inputSize n x y:ℝ)^(5/2+ε) *
            Real.log (2 + (maxWeight J:ℝ)) :=
  Spiral.exists_program_for t r h

end FastLDMI
