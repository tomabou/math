import FastLDMI.Execution.Listing.Lookup
import FastLDMI.Execution.Subcall.Detail

/-! # A closed instruction format with no time fields or expression parameters -/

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

/-- The code belongs to the fixed book, outside the list. In particular
a service command carries just an address and its typed operands. -/
inductive Instruction (b : Book p) where
  | outer (x : CallTree.Simple)
  | line (x : Boundary.Line m i K)
  | control (x : Steps.Event)
  | service (z : Label i) (a : (atLabel b z).body.Arg)

abbrev ProgramList (b : Book p) := List (Instruction b)

namespace Instruction

def ticks : Instruction b → ℕ
  | .outer _ | .line (.unit _) | .control _ => 1
  | .line (.method g) => (Boundary.run p g).time
  | .service z a => ((atLabel b z).body.act a).2.time

def lower : Instruction b → Token
  | .outer x => .outer x
  | .line y => inlineLine p y
  | .control e => .control e
  | .service z a => .expr ((atLabel b z).body.act a).2

theorem same (u : Instruction b) : u.lower.ticks = u.ticks := by
  cases u with
  | line x => cases x <;> rfl
  | _ => rfl

end Instruction

def time (q : ProgramList b) : ℕ := (q.map Instruction.ticks).sum
def lower (q : ProgramList b) : List Token := q.map Instruction.lower

theorem time_eq (q : ProgramList b) : time q = clock (lower q) := by
  have h : Token.ticks ∘ (Instruction.lower (b:=b)) = Instruction.ticks :=
    funext Instruction.same
  rw [time,clock,lower,List.map_map,h]

theorem lower_append (u v : ProgramList b) :
    lower (u ++ v) = lower u ++ lower v := List.map_append

end
end FastLDMI.Listing
