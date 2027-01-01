import FastLDMI.Blocking.Pipe.Wide.LastRule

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

open Epoch.Schedule

theorem prep_price (y : Blueprint) (C n G : ℕ) :
    y.prep n G ≤ 4 * y.bound C n * ((y.setting n G).area.capacity+1) := by
  have j : 2000*y.kit.depth+2000 ≤ y.bound C n :=
    (envelope_data y.kit.depth (C+2000) (pad n)).2.2.2.2.2
  have q : 23000*y.steps+2000 ≤ y.bound C n := by
    rw [y.grid_size] at j
    omega
  have u := (setup_fee y.kit (pad n) (64*G)).trans (Nat.mul_le_mul_right _ j)
  have m := y.launch_cost n G
  have p := Nat.le_mul_of_pos_right (y.bound C n)
    (Nat.succ_pos ((sizes y.kit (pad n) (64*G)).capacity))
  rw [Nat.succ_eq_add_one] at p
  rw [y.capacity,mul_assoc]
  unfold prep install
  scalar_charges

theorem limit (a : Capacity edge) (bal : Curve.Balanced edge.area)
    (f : Within edge C k e n m w) (v : i ≤ edge.area.successes)
    (q : j ≤ 2*i+10*u) :
    edge.area.capacity*edge.root*j ≤
      2*(edge.area.capacity*edge.area.capacity)+10*(e^2*(n*m*u)) := by
  have r := (Nat.mul_le_mul_left edge.root (v.trans
    ((Nat.le_mul_of_pos_left _ bal.top).trans a.weight))).trans_eq a.depth
  have t := Nat.mul_le_mul_left (edge.area.capacity*edge.root) q
  have l := Nat.mul_le_mul_left edge.area.capacity r
  have b := Nat.mul_le_mul_right u (Nat.mul_le_mul
    ((Nat.le_succ _).trans f.area) f.root)
  ring_nf at t l b ⊢
  omega

end Blueprint

end
end FastLDMI.Blocking.Tree.Tier.Wide
