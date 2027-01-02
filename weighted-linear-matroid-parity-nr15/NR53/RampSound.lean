import NR53.RegistryInput
import NR53.RampIds
import NR53.Advanced

/-! A full ordinary request computed from a physical ramp. All addresses are derived from the old masks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary
open Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {m : ℕ} {s : State F} {u v : Mem ℤ}

section

def requestOf (x : Ramp F) : Packing.Call F :=
  let y := orderAt x
  ((y.1,y.2.1),(x.1.1.pairs,pairTips x.1),(x.1.1.rows,x.1.2,x.2.2.2.2),
    (NR53.Interval.scale (5*y.1.1.1.2),0,true))

open Recovery.Extract
variable {x : Ramp F} {k : ℕ}

end

end NR53.Ordinary
