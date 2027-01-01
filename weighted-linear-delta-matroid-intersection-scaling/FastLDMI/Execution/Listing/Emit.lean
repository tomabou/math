import FastLDMI.Execution.Listing.Instruction

/-! # Connecting a sequence of arguments to a concrete service instruction block -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {j : CallTree.Job} {l : List Token} {t : Tape} {z : Label i}

def issue (b : Book p) (z : Label i) :
    Command (atLabel b z).body.Arg → Instruction b
  | .unit e => .control e
  | .feed x => .service z x

def emit (b : Book p) (z : Label i) (u : (atLabel b z).Operands) : ProgramList b :=
  u.map (issue b z)

theorem lower_emit (b : Book p) (z : Label i) (u : (atLabel b z).Operands) :
    lower (emit b z u) = ((atLabel b z).transcript u).map token := by
  have h : Instruction.lower ∘ issue b z =
      token ∘ observe (atLabel b z).body.act := by
    funext x
    cases x <;> rfl
  rw [emit,lower,Slot.transcript,project,List.map_map,List.map_map,h]

theorem paid_emit {u : (atLabel b z).Operands} (h : (atLabel b z).Exec j u) :
    time (emit b z u) = j.ticks := by
  rw [time_eq,lower_emit,clock_map]
  exact h.exact_time (address b z)

/-- Dispatch follows the actual task instance. The command stream
contains no slot for the task, its result or its duration. -/
inductive Step (b : Book p) : Boundary.Op m i K → ProgramList b → Prop where
  | outer (x) : Step b (.basic x) [.outer x]
  | line (x) : Step b (.instruction x) [.line x]
  | service {j z u} (d : (atLabel b z).Exec j u) : Step b (.service j) (emit b z u)

theorem Step.project {e : Boundary.Op m i K} {u : ProgramList b} (h : Step b e u) :
    Subcalls.Detail b e (lower u) := by
  cases h with
  | outer => exact .outer _
  | line => exact .localRun _
  | service d =>
    rw [lower_emit]
    exact .serve (d.receipt (address b _))

theorem step_exists {e : Boundary.Op m i K} (h : Subcalls.Detail b e l) :
    ∃ u, Step b e u ∧ lower u = l := by
  cases h with
  | outer => exact ⟨_,.outer _,rfl⟩
  | localRun => exact ⟨_,.line _,rfl⟩
  | serve h =>
    obtain ⟨z,u,d,e⟩ := lookup h
    exact ⟨_,.service d,by rw [lower_emit,e]⟩

end
end FastLDMI.Listing
