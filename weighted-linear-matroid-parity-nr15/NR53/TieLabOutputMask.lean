import NR53.TieLabOutputTime
import NR53.LaneReducedHeight

/-! Read the returned mask at the original pair index, including degenerate inputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

variable (x : Input F) (s : Mem Bool)

/-- At nondegenerate inputs exactly `pairs` entries are copied. Boolean entries retain
their original pair number and the default outside this range is false. -/
theorem output_bit (a : 0 < x.rows) (i : ℕ) :
    tab false (outputCells x) s i = if i < x.pairs then s i else false := by
  rw [outputCells,ite_eq_left a]
  rfl

theorem empty_mask (h : x.rows = 0 ∨ x.pairs = 0) :
    tab false (outputCells x) s = noneChosen := by
  have k : outputCells x = 0 := by unfold outputCells;split <;> omega
  rw [k]
  funext i
  simp [tab,noneChosen]

theorem output_correct (c : x.correct s) : x.correct (tab false (outputCells x) s) := by
  by_cases h : 0 < x.rows ∧ 0 < x.pairs
  · have e : x.decode (tab false (outputCells x) s) = x.decode s := by
      ext i
      simp [Input.decode,output_bit x s h.1]
    rw [Input.correct,e]
    exact c
  rw [empty_mask x s (by omega)]
  exact empty_correct x h

end NR53.Flow
