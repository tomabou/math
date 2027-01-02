import NR15.Bridge.Join
import NR15.Gross.Perform
import NR15.Flag.EpochComplete
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15


open NR53 NR15.Flag NR15.Digit NR15.Mid NR15.Cost
open NR15.Root.High
variable {F : Type} [Field F] [DecidableEq F] {δ σ μ ε : ℝ} {n d : ℕ}


theorem high_supply (F : Type) [Field F] [DecidableEq F] : Root.High.Supply F := by
  intro δ p _
  obtain ⟨H,y⟩ := Flag.Aux.Epoch.program F p 4194304
  exact ⟨4194304,H,le_rfl,y,Bay.canPivot F p le_rfl H.k⟩

theorem summit_exit (e : Boot.Safe d σ μ) (p : Boot.Proven F σ) :
    Nonempty (Summit.Exit F (Cost.beta (d+1)+μ)) :=
  Root.High.summit (high_supply F) e p

theorem of_middle (h : Mid.Solved F) (e : 0 < ε) : Goal F ε :=
  h.goal (high_supply F) e

end NR15
