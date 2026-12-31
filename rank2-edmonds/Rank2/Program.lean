import Rank2.Uniform.Bounded

/-!
# Executable generator for both output modes

The arguments of `program` are the slack index, three dimensions and
a Boolean. There are no field operations during generation. All accesses
to actual entries occur during execution by `Code.run`.
-/
set_option autoImplicit false
namespace Rank2
open Synth

/-- Use the direct expansion when its certified bound fits within
4096 N². Otherwise use bounded synthesis. -/
def program (s : ℕ) : Family := Reference.useSmall 4096 (bounded s)

theorem program_rate_of {s : ℕ} {ε : ℝ} (hs : Covered s) (he : slack s ≤ ε) :
    Contract ε (program s) :=
  Reference.certified ((slack_pos _).trans_le he) (bounded_rate hs he) 4096

end Rank2
