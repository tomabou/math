import NR53.CountUpdate
import NR53.CountReload
import NR53.RoundsBounds
import NR53.AdaptAux
import NR53.AdaptField
import NR53.RoundsBox
import NR53.FirstInflate
import NR53.HeightCycle

/-! Track the real number of records through a move, the pivot
replacement and the reindexing of the new dictionary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}

section
open Restart
variable {j q N : ℕ} {s : State F}

theorem prepared_count (z : Job F) :
    branches (prepare z) = branches z.2 := by
  unfold branches Phys.Reader.Collect.mass Phys.Reader.Collect.scoreAt
  rfl

end

/-! Count one batch only for each active round. Use this bound both for
the old dictionary and for the total number of records presented to a restart. -/
section
variable {s : State F} {a b j : ℕ}
variable {t : Trial F}

def held (s : State F) := branches s.2.2.1.1

theorem nothing_held (x : Launch.Task F) : held (init x) = 0 := by
  unfold held branches Phys.Reader.Collect.mass
  exact sum_eq_zero (fun i _ => Phys.Reader.Collect.score_zero i rfl)

variable (h : Starts x c) (v : Service k δ d) (e : 0 < δ)
include h v e

end

end NR53.Branched.Rounds
