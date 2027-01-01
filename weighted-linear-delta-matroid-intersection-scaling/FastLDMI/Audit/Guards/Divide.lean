import FastLDMI.Audit.Guards.Core
import FastLDMI.Odd.Solve

/-! # The procedure calls used in the branches of FastLDMI.Odd.solve -/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {K : Type} [Field K] [DecidableEq K] {d p : ℕ}

def solvePath (s : Seed) (bank : Bank) (P : Problem K d p) :
    ControlFlow.Block (Solutions K d p) :=
  let check : List Arms.Dag.Scalar := [.read,.read,.jump,.jump]
  let progress : List Arms.Dag.Scalar := [.read,.read,.read,.read,.jump,.jump,.jump,.jump]
  if d ≤ 8 then
    .use (.matrix (direct s P)) fun z => .finish z check
  else
    .use (.matrix (prepare s P)) fun b =>
      if b.left.size < d ∧ b.right.size < d then
        .use (.matrix (b.runFirst P)) fun l =>
        .use (.matrix (b.runSecond bank P)) fun r =>
        .use (.matrix (solve s bank l)) fun x =>
        .use (.matrix (solve s bank r)) fun y =>
        .use (.matrix (b.runJoin bank P x y)) fun z =>
        .finish z (check ++ progress ++ [.jump,.jump,.jump,.jump,.jump])
      else
        .use (.matrix (direct s P)) fun z =>
        .finish z (check ++ progress ++ [.jump])

private theorem fork_time (a l r x y z : ℕ) :
    a + (l + (r + (x + (y + (z + 17))))) =
    checkCost + a + progressCost + 1 + l + 1 + r + 1 + 1 + 1 + z + x + y := by
  unfold checkCost progressCost
  omega

private theorem local_time (a z : ℕ) :
    a + (z + 13) = checkCost + a + progressCost + 1 + z := by
  unfold checkCost progressCost
  omega

theorem solve_charged (s : Seed) (bank : Bank) (P : Problem K d p) :
    (solvePath s bank P).run = solve s bank P := by
  rw [solve.eq_def,solvePath]
  dsimp only
  split
  · simp only [ControlFlow.Block.run,Action.reply,Action.time]
    exact congrArg (Result.mk _) (Nat.add_comm _ checkCost)
  · simp only [ControlFlow.Block.run,Action.reply,Action.time]
    split
    · simp only [ControlFlow.Block.run,Action.reply,Action.time]
      exact congrArg (Result.mk _) (fork_time _ _ _ _ _ _)
    · simp only [ControlFlow.Block.run,Action.reply,Action.time]
      exact congrArg (Result.mk _) (local_time _ _)

end
end FastLDMI.Odd
