import Rank2.Forest.Geometry

/-! Exact rational checks for the small range and both intermediate ranges.
Each call of the rectangular algorithm uses these fixed exponents. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Stripe
open MM
open OAI.LinearAlgebra.MatrixExponent

structure Band (β x e : ℝ) : Prop where
  nonneg : 0 ≤ x
  narrow : x ≤ β
  large : β ≤ 1
  scalar : 2+β ≤ e
  shift : 9/4+x ≤ e
  cycle : ∀ ε : ℝ, 0 < ε → Growth β x (e-1+ε)
  epoch : ∀ ε : ℝ, 0 < ε → Growth 1 β (e-1-x+β+ε)

structure MiddleBand (α β x : ℝ) : Prop extends Band β x (599/200) where
  left : 0 ≤ α
  right : α ≤ x
  threshold : 1-α ≤ β
  anchors : 2+β+(1-α)/4 ≤ 599/200
  internal : 2+3*(1-α)/2 ≤ 599/200

local macro "solve_rectangular_growth" : tactic =>
  `(tactic| (intro ε hε; apply growth <;>
    norm_num [Rectangle.U,Rectangle.benchmark] <;> linarith))

theorem small : Band (1/2) 0 (5/2) := by
  constructor <;> first | (solve | norm_num) | solve_rectangular_growth

theorem medium : MiddleBand (49/100) (41/50) (17/25) := by
  constructor
  · constructor <;> first | (solve | norm_num) | solve_rectangular_growth
  all_goals norm_num

theorem high : MiddleBand (17/25) (91/100) (18/25) := by
  constructor
  · constructor <;> first | (solve | norm_num) | solve_rectangular_growth
  all_goals norm_num

end Rank2.Forest.Stripe
