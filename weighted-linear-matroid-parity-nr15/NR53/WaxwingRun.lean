import NR53.Machine
import NR53.Amortized

/-! Save each state of a bounded iteration, including its initial state. Reading the old state, incrementing the destination and storing the new state are explicit instructions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset
variable {F X Y : Type} [Field F] [DecidableEq F] {a : X} {s : Y} {k : ℕ}
namespace Chronicle

section

variable (p : Code F ((X × ℕ) × Y) Y)

def history (a : X) (s : Y) : ℕ → Y
  | 0 => s
  | i+1 => (p.run ((a,i),history a s i)).1

def outlay (a : X) (s : Y) (i : ℕ) :=
  (p.run ((a,i),history p a s i)).2

end

end Chronicle

end NR53.Front.Look.ScanEnv
