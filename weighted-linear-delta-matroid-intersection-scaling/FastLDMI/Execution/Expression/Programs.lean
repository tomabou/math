import FastLDMI.Execution.Expression.Ring
import FastLDMI.Numeric.Entry.Code.Bound

/-! The closed first-digit and carry programs pass the restriction check for arbitrary dimensions and fields. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

theorem first_ring (K : Type) [Field K] (i : ℕ) (h : 0 < m) :
    ringExpr (First.program K i h) = true := by rfl

theorem carry_ring (K : Type) [Field K] (m i : ℕ) :
    ringExpr (Carry.program K m i) = true := by rfl

end FastLDMI.Steps
