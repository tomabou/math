import Rank2.Large.Stage
import Rank2.Reach.Speed
import Rank2.Reach.Rows
import Rank2.Merge.Many
import Rank2.Assembly.Theorem

/-! Discharge the first stage with the remaining small-gap primitive. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

theorem first_stage (hw : Stage.Warm (1/2)) {ε : ℝ} (he : 0 ≤ ε) : Stage.Batch ε :=
  Large.Batch.speed Reach.structure_proof (Reach.speed hw) (Merge.many _ (by norm_num)) he

theorem from_local {ε : ℝ} (hε : 0 < ε) (localStage : Stage.Local (ε/2))
    (middle : Stage.Middle (ε/2)) (warm : ∀ δ : ℝ, 0 < δ → Stage.Warm δ) : Target ε :=
  assemble hε (first_stage (warm _ (by norm_num)) (by linarith)) localStage middle
    (warm _ (by positivity))

end Rank2

