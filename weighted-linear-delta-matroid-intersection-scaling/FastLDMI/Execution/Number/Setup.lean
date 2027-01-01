import FastLDMI.Execution.Number.Sizing

/-! The second program receives the projected size as both its extent and its input. The only extra events inside setup are two loads and the transfer to that program. -/

namespace FastLDMI.Steps
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
open Global
variable {D n x y N C : ℕ}

def afterSizing (D : ℕ) (d : Evaluation Dimensions) : Evaluation Margin.Settings :=
  (projectSize d).compose (fun N => runLimits N D 300)

def runPreparation (D n x y : ℕ) : Evaluation Margin.Settings :=
  afterSizing D (runSizing n x y)

theorem preparation_exact (D n x y : ℕ) :
    (runPreparation D n x y).Emits
      (prepareDims D n x y).out (prepareDims D n x y).ticks := by
  let d := Dispatch.eval sizing (n,x,y)
  have a : (projectSize (runSizing n x y)).Emits d.out.2.2 (d.ticks + 2) := size_exact n x y
  have b := number_dispatch (Margin.setup d.out.2.2 D 300) d.out.2.2
  dsimp only [prepareDims]
  exact Emits.compose (q:=fun N => runLimits N D 300) a b

theorem preparation_eq (D n x y : ℕ) :
    (runPreparation D n x y).numberValue = prepareDims D n x y := by
  obtain ⟨v,e⟩ := preparation_exact D n x y
  rw [Evaluation.numberValue,v,e]

theorem preparation_chosen (h : 0 < D) (n x y : ℕ) :
    Margin.Chosen (size (Reduction.Physical.labels n x y)) D 300
      (runPreparation D n x y).value := by
  rw [(preparation_exact D n x y).1]
  exact prepareDims_chosen h n x y

/-- Transfer to the physical program after setup has returned. -/
def enterProgram (D n x y : ℕ) : Evaluation Margin.Settings :=
  let e := runPreparation D n x y
  ⟨e.value,e.events ++ [.jump]⟩

theorem enterProgram_exact (D n x y : ℕ) :
    (enterProgram D n x y).Emits
      (prepareDims D n x y).out ((prepareDims D n x y).ticks + 1) := by
  obtain ⟨v,e⟩ := preparation_exact D n x y
  exact ⟨v,by simp only [enterProgram,List.length_append,e];rfl⟩

theorem enterProgram_bound (h : 0 < D) (n x y : ℕ) :
    (enterProgram D n x y).events.length ≤ overhead D * LDMI.inputSize n x y :=
  (enterProgram_exact D n x y).2.trans_le (prepareDims_le h n x y)

end FastLDMI.Steps
