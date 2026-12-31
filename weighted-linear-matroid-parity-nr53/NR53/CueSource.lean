import NR53.CueFlat
import NR53.SealRefresh

/-! Convert a strip, an active mask and the raw list to two actual replay requests. All inputs are physical data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Cue
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}

abbrev Work (F : Type) := ℕ × Source F
def send (z : Work F) (b : Pool) : Log.Renew.Tasks :=
  Log.Renew.tasks z.2.1.1.1 z.2.2.2.1 z.1 z.2.1.1.2 b.2.2.2 b.1 b.2.1
def route (z : Work F) := send z (collect z.2)

end NR53.Reserve.Cue
