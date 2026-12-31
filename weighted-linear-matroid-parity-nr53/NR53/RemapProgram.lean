import NR53.RemapAll
import NR53.RemapData

/-! A single deterministic program for all postorder contact forms. Runtime is expressed in the actual number of records before chain compression. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap
open Finset Nested Postorder PartialMove Elim
variable {F : Type} [Field F] [DecidableEq F] {x : Work F}
  {o a b i j k : ℕ} {D : Grid F}
variable {ι : Type*} {w : ι → Work F} {s : ℝ} {T : ι → ℝ}

def bill (s : ℝ) (x : Work F) := Batch.bound s x.input

open Wedge Wedge.Spin

end NR53.Contacts.Remap
