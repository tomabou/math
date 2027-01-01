import FastLDMI.Audit.CallTree.Digit

/-! # Recovering the exact local and physical clocks from a digit log -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


def commandPart : Item E → Option (Command E)
  | .instruction _ => none
  | .command c => some c

def localPart : Item E → Option Steps.Event
  | .instruction e => some e
  | .command _ => none

def commands (l : Log E) := l.filterMap commandPart
def code (l : Log E) := l.filterMap localPart
def commandTime (u : List (Command E)) := (u.map Command.ticks).sum

/-- Every emitted numerical operation contributes one. Each physical
event contributes only its own certified duration. -/
theorem split_clock (l : Log E) :
    tally l = ⟨(code l).length,commandTime (commands l)⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> rw [tally,ih] <;> apply clock_eq <;>
      simp [commands,code,commandTime,commandPart,localPart,Item.cost,Nat.add_comm]

theorem command_count (l : Log E) :
    (commands l).length + (code l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l h =>
    cases a <;> simp only [commands,code,List.filterMap_cons,commandPart,localPart,
      List.length_cons] at * <;> omega

theorem cmd_append (i j : Log E) : commands (i ++ j) = commands i ++ commands j :=
  List.filterMap_append

theorem cmd_instructions (E : Engine t m I K X) (es : List Steps.Event) :
    commands (instructions E es) = [] := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem cmd_operations (E : Engine t m I K X) (e : Steps.Evaluation A) :
    commands (operations E e) = [] := cmd_instructions E _

theorem cmd_issue {q : Request (Fin t) (Fin m)} {s : X} {n : ℕ}
    (r : E.call x q s n) : commands (issue r) = [Command.mk x q s n r] := by
  rw [issue,cmd_append,cmd_instructions]
  rfl

end FastLDMI.CallTree
