import NR53.Issued
import NR53.RoundsData

/-! Expose the area and the special-step count of a concrete prefix. Cleanup never charges a second numerical move. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds

/-! Identify both clocks of the numerical accounting with the branch and the width produced by clipping and bisection. -/
section
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}

section
variable {s : State F}
  {G : Locations x.1.rows x.2.1 (count (treeAt x s)+1)}
local notation "U" => view x s

def data (x : Launch.Task F) (s : State F) : Job F := (job x s).1.1.1
def length (x : Launch.Task F) (s : State F) := extent (data x s)

end

/-! The ledger is measured along a single execution, including the price-tree clock of the special steps. -/
section
variable {s : State F} {a b j : ℕ}

def liveCount (x : Launch.Task F) (s : State F) := (view x s).live.card

variable (h : Starts x c) (v : Service k δ d) (e : 0 < δ)
include h v e

end

end

end NR53.Branched.Rounds
