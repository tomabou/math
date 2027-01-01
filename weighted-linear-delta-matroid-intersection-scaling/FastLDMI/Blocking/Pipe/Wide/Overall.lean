import FastLDMI.Blocking.Pipe.Wide.LaunchCost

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

theorem aggregate (a : Capacity edge) (bal : Curve.Balanced edge.area)
    (f : Within edge C k e n m w) (v : i ≤ edge.area.successes) (q : j ≤ 2*i+10*u) :
    edge.area.capacity*edge.area.capacity*edge.speed + edge.area.capacity*edge.root*j ≤
      10*(e^5*targetUnits n m w u) := by
  have r := limit a bal f v q
  have t := Nat.mul_le_mul (Nat.mul_self_le_mul_self ((Nat.le_succ _).trans f.area)) f.speed
  have y := Nat.le_mul_of_pos_right (edge.area.capacity*edge.area.capacity)
    (Slots.speed_pos a bal)
  have l := Nat.mul_le_mul_right (n*m*u)
    (Nat.pow_le_pow_right f.pos (by decide : 2 ≤ 5))
  unfold targetUnits
  ring_nf at r t y l ⊢
  omega

theorem search_bound (a : Capacity edge) (bal : Curve.Balanced edge.area)
    (f : Within edge C k e n m w) (v : i ≤ edge.area.successes) (q : j ≤ 2*i+10*u) :
    10^28*searches edge.area.capacity*edge.fund C j ≤
      10^32*(e^7*targetUnits n m w u) := by
  have l := aggregate a bal f v q
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ f.searches)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 400 f.price) l)).trans ?_
  ring_nf
  omega

theorem area_size (f : Within edge C k e n m w) (u : ℕ) :
    e^3*(edge.area.capacity+1)^2 ≤ e^7*targetUnits n m w u := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f.area 2)).trans ?_
  have r := Nat.mul_le_mul (Nat.pow_le_pow_right f.pos (by decide : 5 ≤ 7))
    ((Nat.le_mul_of_pos_right (n^2) f.active).trans
      (show n^2*w ≤ targetUnits n m w u from Nat.le_add_right ..))
  exact le_trans (le_of_eq (by ring)) r

end Blueprint

end
end FastLDMI.Blocking.Tree.Tier.Wide
