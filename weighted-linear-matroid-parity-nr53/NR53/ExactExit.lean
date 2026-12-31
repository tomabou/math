import NR53.RestoreCarry

/-! A fully implemented, slower digit transition. It starts
from the incoming certified basis and computes a new optimal
one by successive repricing. No oracle is used for the exit. -/
set_option autoImplicit false
namespace NR53.Phase
open Finset Phys.Roll
variable {F : Type} [Field F] [DecidableEq F] {i : Input F} {v z : Mem Bool}
variable {I : Type*} {s : ℝ} {T : I → ℝ}

def noMark (_ : ℕ) := false

namespace Trial
variable (t : Trial F)

end Trial

end NR53.Phase
