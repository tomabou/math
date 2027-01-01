import FastLDMI.Execution.Control.Size

/-! Join the two numerical traces at the size actually read. All annotations are bounded by a cubic polynomial in the public dimension. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Global Reduction.Physical Numeric.Dynamic.Margin

def preparationNotes (D n x y : ℕ) : Sheet :=
  let N := (runSizing n x y).value.2.2
  sheet sizing.code (n,x,y) ++ mark [.load,.load] ++ mark [.jump] ++
    sheet (setup N D 300).code N ++ mark [.jump]

theorem erase_preparation (D n x y : ℕ) :
    erase (preparationNotes D n x y) = (enterProgram D n x y).events := by
  simp only [preparationNotes,erase_join,erase_mark,erase_sheet,
    enterProgram,runPreparation,afterSizing,projectSize,compose,runSizing,runLimits,runProg]

theorem preparation_safe (d : 0 < D) (n x y : ℕ) :
    Within (room (size (labels n x y)) D 300) (preparationNotes D n x y) := by
  let N := size (labels n x y)
  have p : 0 < N := positive _
  have a : N ≤ room N D 300 := by unfold room;ring_nf;omega
  have s := (dimensions_safe n x y).widen a
  have e : (runSizing n x y).value.2.2 = N := (size_exact n x y).1
  unfold preparationNotes
  dsimp only
  rw [e]
  exact within_join.mpr ⟨within_join.mpr ⟨within_join.mpr
    ⟨within_join.mpr ⟨s,bare _ _⟩,bare _ _⟩,parameters_safe p d⟩,bare _ _⟩

theorem bound_by_input (d : 0 < D) (n x y : ℕ) :
    Within (room (30000 * LDMI.inputSize n x y) D 300) (preparationNotes D n x y) := by
  have w : size (labels n x y) ≤ 64*(421*LDMI.inputSize n x y) := Nat.mul_le_mul_left _ (dim_bound ..)
  have e : size (labels n x y) ≤ 30000*LDMI.inputSize n x y := by omega
  have t : room (size (labels n x y)) D 300 ≤ room (30000*LDMI.inputSize n x y) D 300 := by
    unfold room
    gcongr
  intro i hi j hj
  exact (preparation_safe d n x y i hi j hj).trans t

end FastLDMI.Steps.Arithmetic
