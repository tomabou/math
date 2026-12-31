import Rank2.CheckRank.StrategySteps

/-! The backward recursion is on the remaining weighted depth. -/
set_option autoImplicit false
namespace Rank2.Synth.Strategy

open Audit

def solve (j : Job) : (w d : ℕ) → Frame d → Trial (Plan j d)
  | 0, _, s => exits j s
  | w+1, d, s =>
    step j s w (fun a => solve j w (d+1) a)
      (fun o a => solve j (w+1-o.cost) (d+1) a)
      (fun a => solve j w d a)
termination_by w _ _ => w
decreasing_by
  all_goals first | omega | have := TreeList.positive o; omega

theorem solve_ok (j : Job) (w d : ℕ) (s : Frame d) :
    (solve j w d s).Solves (Admits j s w) (budget j w d) := by
  induction w using Nat.strong_induction_on generalizing d with
  | h w ih =>
    cases w with
    | zero =>
      rw [solve]
      exact (exits_ok j s).change (shape_zero j s) (by simp [budget])
    | succ w =>
      rw [solve]
      refine step_ok j s (fun a => ih w (by omega) _ a) ?_ ?_
      · intro o a
        have := TreeList.positive o
        exact (ih _ (by omega : w+1-o.cost < w+1) _ a).weaken (budget_mono (by omega) le_rfl)
      intro a
      exact (ih w (by omega) _ a).weaken (budget_mono le_rfl (by omega))


end Rank2.Synth.Strategy
