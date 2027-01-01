import FastLDMI.Blocking.Pipe.Wide.Overall

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Boarding Format
variable {r N n C L M G p b u v w m a q k t i j H e : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {edge : Slots} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}
namespace Blueprint
variable {y : Blueprint}

theorem natural_price (a : Capacity edge) (bal : Curve.Balanced edge.area)
    (f : Within edge C k e n m w) (v : i ≤ edge.area.successes) (q : j ≤ 2*i+10*u)
    (z : t ≤ 4*e*(edge.area.capacity+1)) (L : ℕ) :
    t + (2000*(edge.area.capacity+1)^2 + executionFee edge C k (endFee L e n w) j) ≤
      (L+10^33+2000000000000000)*e^7*targetUnits n m w u := by
  have b₀ := search_bound a bal f v q
  have h := area_size f u
  have h₀ := Nat.mul_le_mul (cube f.pos)
    (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) (edge.area.capacity+1))
  rw [mul_assoc] at z
  have z₀ := z.trans (Nat.mul_le_mul_left 4 (h₀.trans h))
  have b₁ := (local_prices (N:=edge.area.capacity) f.pos f.height f.price).trans
    (Nat.mul_le_mul_left _ h)
  have b₂ := Nat.mul_le_mul_left L (Nat.mul_le_mul
    (Nat.pow_le_pow_right f.pos (by decide : 3 ≤ 7))
    (show n^2*w ≤ targetUnits n m w u from Nat.le_add_right ..))
  unfold executionFee campaignFee endFee
  rw [mul_assoc 3 (volumePrice ..),mul_assoc (L+10^33+2000000000000000),add_mul,add_mul]
  omega

end Blueprint

end
end FastLDMI.Blocking.Tree.Tier.Wide
