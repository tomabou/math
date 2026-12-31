import NR53.RecordWireData
import NR53.PulseSet
import NR53.AlarmRead

/-! Construct an endpoint constraint or contact constraint by a bounded number of scalar operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse.Journal
open EchoCheck Wires
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : X → Data F} {w : X → Motion} {i j : X → ℕ} {z : X → MapData F}
variable {y : X → Drive F} {q : X → Mem ℕ} {p : X → Sites}
open Alarm
variable {e : X → Token} {d : X → Alarm.Record}

/-! The cost of testing, solving and retaining the event corrections is linear in the size of the journal times a logarithm. -/

def work (n c : ℕ) := smallTime n (c+(c+c))

end NR53.Front.Pulse.Journal
