import NR15.Root.HxConclude
import NR15.Boot.Reduce
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15


open NR53 NR15.Flag NR15.Digit NR15.Mid NR15.Cost
open NR15.Root.High
variable {F : Type} [Field F] [DecidableEq F] {δ σ μ ε : ℝ} {n d : ℕ}


/-- A paid implementation of the middle band with a polynomial logarithmic bound
on the fuel multiplier. -/
def Mid.Solved (F : Type) [Field F] [DecidableEq F] :=
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1/2 → ∀ n : ℕ, ∃ (S Z : Type) (r : Engine F S Z) (d q k j : ℕ),
    Mid.Engine.PaidSteps r δ d n q ∧ ∀ t, r.factor t + 1 ≤ k * (Mid.logs t)^j

theorem Mid.Solved.exit (h : Mid.Solved F) (y : 3/2 < σ) (x : Summit.Exit F σ) :
    Boot.Proven F σ := by
  let δ := min (σ - 3/2) (1/2)
  have v : 0 < δ := lt_min (by linarith) (by norm_num)
  have r : 3/2 + δ ≤ σ := by linarith only [show δ ≤ σ-3/2 from min_le_left ..]
  obtain ⟨S,Z,r₀,d,q,k,j,e,a⟩ := h δ v (min_le_right ..) x.small
  exact (Mid.assemble x e v r a).available y (by linarith)

theorem Mid.Solved.lift (h : Mid.Solved F) (u : Root.High.Supply F) :
    Boot.liftable F := by
  intro d σ μ v p
  obtain ⟨e⟩ := Root.High.summit u v p
  exact h.exit (by linarith only [beta_gt (d+1),v.pos]) e

theorem Mid.Solved.goal (h : Mid.Solved F) (u : Root.High.Supply F) (e : 0 < ε) :
    Goal F ε :=
  (Boot.improve (h.lift u) e).goal e

end NR15
