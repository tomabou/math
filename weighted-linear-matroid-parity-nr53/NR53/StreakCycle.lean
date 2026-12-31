import NR53.CountBounds
import NR53.StreakSource
import NR53.StreakWalk

/-! The carried and post-compression sizes are linear in the width and the number of active rounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
open Restart
variable {j q N : ℕ} {s : State F}

theorem compressed_move {m p r : ℕ} {A : Mat F m p} {w : Fin p → ℤ} {J : Selection p}
    {S : Selection m} {L : Prices m r} {z : Depot F}
    (u : Branched.Ready A w J S L z) (t : ℕ) (l : z.1.1.1.1.1 ≤ N) :
    towerRuns (moved z t) + (moved z t).1.1.1.1.1 ≤ branches z + 9*N := by
  obtain ⟨n,U,H,v₀,e₀,D,R,P,f,m,g,y⟩ := u
  have a := Front.walk (y.stacked t)
  have r : (moved z t).1.1.1.1.1 = n := (congrArg Prod.fst a.finished.2.2).trans y.length
  have b : n ≤ N := y.length.symm.trans_le l
  unfold branches towerRuns
  rw [r,y.length]
  refine (Nat.add_le_add_right a.runs_bound n).trans ?_
  rw [add_assoc]
  exact Nat.add_le_add (Phys.Reader.Collect.runs_mass _ _) (by omega)

variable (h : Starts x c) (v : Service k δ d) (e : 0 < δ)
include h v e

end NR53.Branched.Rounds
