import FastLDMI.Algorithm
import FastLDMI.WholeLog
import FastLDMI.Execution.Projection

/-!
# Deterministic intersection with an operational clock

For any positive exponent slack there is one fixed finite program.
There is a unique answer **and finite execution record** on each input.
Cost is a function of this record alone. The projection agrees with
the high-level timed pseudocode for every output and every duration.
-/

open LDMI
namespace FastLDMI
open Global.Concrete

noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}

/-- Instantiates the execution record with the fixed compiled algorithm. -/
abbrev RunLog (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :=
  Operational.Record (compiled a) test n x y

/-- A finite derivation with no external time input. -/
def Runs (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : RunLog a test n x y) : Prop :=
  Operational.run (compiled a) test J s l

theorem executes_iff_runs (a : IntegerAlgorithm) (test : ZeroOracle z)
    {J : IntegerInput n x y K} (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    Executes a test J s t ↔ ∃ l, Runs a test J s l ∧ t = l.cost :=
  Operational.physical_iff (compiled a) test h s t

/-- The algorithm and constant precede the field and all input data.
Finite termination and determinism apply to the entire record.
The answer includes both private witnesses, or certifies infeasibility.
The cost counts setup, the reduction, every digit and final decoding. -/
theorem integer_five_halves_traced (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × RunLog a test n x y, Runs a test J o.1 o.2) ∧
      (∀ s t, Executes a test J s t ↔ ∃ l, Runs a test J s l ∧ t = l.cost) ∧
      ∀ s l, Runs a test J s l →
        IntegerSpec J s ∧
        (l.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,hC,bound⟩ := integer_five_halves ε hε
  refine ⟨a,C,hC,?_⟩
  intro K _ z test n x y J h
  have project := executes_iff_runs a test h
  obtain ⟨⟨⟨s,t⟩,d,_⟩,e⟩ := bound K z test n x y J h
  obtain ⟨l,r,_⟩ := (project s t).mp d
  refine ⟨⟨(s,l),r,?_⟩,project,fun u v g => e _ _ ((project u v.cost).mpr ⟨v,g,rfl⟩)⟩
  rintro ⟨u,v⟩ g
  obtain ⟨i,j⟩ := Operational.single (compiled_fixed a) g r
  exact Prod.ext i j

end
end FastLDMI

