import FastLDMI.Execution.Number.Dispatch
import FastLDMI.Global.Join.Plan

/-! The sizing program computes all three dimensions. Two field reads retrieve the numerical bound from the third position of its result. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
open Global
variable {D n x y N C : ℕ}

def runSizing (n x y : ℕ) : Evaluation Dimensions :=
  runProg sizing (n,x,y)

theorem sizing_exact (n x y : ℕ) :
    (runSizing n x y).Emits (dimensions (n,x,y)) (sizing.time (n,x,y)) :=
  prog_exact sizing (n,x,y)

theorem sizing_bound (n x y : ℕ) :
    (runSizing n x y).events.length ≤ 500 :=
  (prog_bound sizing (n,x,y)).trans sizing_small

def projectSize (d : Evaluation Dimensions) : Evaluation ℕ :=
  ⟨d.value.2.2,d.events ++ [.load,.load]⟩

theorem size_exact (n x y : ℕ) :
    (projectSize (runSizing n x y)).Emits (size (Reduction.Physical.labels n x y))
      (sizing.time (n,x,y) + 2) := by
  obtain ⟨a,b⟩ := sizing_exact n x y
  simp only [projectSize,Emits,a,List.length_append,b]
  exact ⟨rfl,rfl⟩

def runLimits (N D C : ℕ) : Evaluation Margin.Settings :=
  runProg (Margin.setup N D C) N

theorem limits_exact (N D C : ℕ) :
    (runLimits N D C).Emits (Margin.parameters N D C N) ((Margin.setup N D C).time N) :=
  prog_exact (Margin.setup N D C) N

theorem limits_bound (N D C : ℕ) :
    (runLimits N D C).events.length ≤ 1000*(1+D+C)*(N+1) :=
  (prog_bound (Margin.setup N D C) N).trans (Margin.setup_size N D C)

theorem limits_chosen (p : 0 < N) (d : 0 < D) (c : 2 ≤ C) :
    Margin.Chosen N D C (runLimits N D C).value := by
  rw [(limits_exact N D C).1]
  exact (Margin.setup_run p d c).1

end FastLDMI.Steps
