import FastLDMI.Complete
import FastLDMI.Execution.Number.Trace

/-! # The actual public execution, from sizing to the last signed digit -/

open LDMI
namespace FastLDMI.Runs
open Operational Global.Concrete Steps Reduction.Physical Scaling.DigitSteps
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 350000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : RunLog a test n x y}

theorem setup (r : Runs a test J s l) :
    let d := runSizing n x y
    let p := runLimits d.value.2.2 (compiled a).degree 300
    l.setup = d.events ++ [Steps.Event.load,.load] ++ [.jump] ++ p.events ++ [.jump] ∧
      l.cost = d.events.length + 2 + 1 + p.events.length + 1 + Whole.ticks l.tape := by
  dsimp only
  have e : l.setup = (enterProgram (compiled a).degree n x y).events := r.1
  refine ⟨e.trans (preparation_trace _ _ _ _).2,?_⟩
  rw [Transcript.cost,e,preparation_work]

theorem overhead (r : Runs a test J s l) :
    4 ≤ l.setup.length ∧
    l.setup.length ≤ Global.overhead (compiled a).degree * inputSize n x y := by
  have e : l.setup = (enterProgram (compiled a).degree n x y).events := r.1
  rw [e]
  refine ⟨?_,enterProgram_bound (compiled a).positive n x y⟩
  rw [preparation_work]
  omega

theorem order (h : IsSkew J) (r : Runs a test J s l) :
    ∃ k ≤ Scaling.horizon (64 * dim n x y) (maxWeight J),
      Whole.highlights l.tape = .first :: rounds k := by
  letI := test.equality
  let v := (install (compiled a) K n x y).pages
  have p : v.multiplier = 64 := rfl
  have w : 0 < v.multiplier := by rw [p]; decide
  have e := Whole.order_outer v w h r.2
  rw [p] at e
  exact e

end
end FastLDMI.Runs

