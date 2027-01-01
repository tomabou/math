import FastLDMI.Execution.Recording.Contents
import FastLDMI.Execution.Recording.Geometry
import FastLDMI.Execution.Stored.Instruction

/-! # Operands of the five demand operations -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

variable [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Layout K T] [Layout K I]

def attempt : Saved.Attempt T I K n → Datum K
  | .ask a b => .pair (.natural 0) (record K (a,b))
  | .prepare a => .pair (.natural 1) (record K (a))
  | .pass a => .pair (.natural 2) (record K (a))
  | .solve a => .pair (.natural 3) (record K (a))
  | .reply a b => .pair (.natural 4) (record K (a,b))

instance : Layout K (Saved.Attempt T I K n) where
  write := attempt
  faithful := by
    intro x y h
    cases x <;> cases y <;> simp_all [attempt]

end
end FastLDMI.Recording
