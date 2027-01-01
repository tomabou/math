import FastLDMI.Blocking.Pipe.Wide.Execution
import FastLDMI.Blocking.Pipe.Tier.Ordinary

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

theorem regular (s : Curve.PairSeed) (p : 0 < b) (h : j ≤ 7*r) :
    Curve.Balanced (grid s b r j).area := by
  constructor <;> simp only [grid,←pow_add]
  all_goals first | exact pow_pos p _ | exact le_rfl |
    exact Nat.pow_le_pow_right p (by omega) | congr 1 <;> omega

theorem balance (y : Blueprint) (n G : ℕ) :
    Curve.Balanced (y.setting n G).area :=
  regular _ (y.base_pos n) (Nat.le_of_lt_succ (y.key n G).value.isLt)

theorem room (y : Blueprint) (u : p+1 ≤ n) (g : 0 < G) (h : G^40 ≤ n^7) :
    Boarding.Room (y.setting n G).area p (Epoch.Schedule.height y.kit n) G := by
  have t := y.balance n G
  have f := (y.hits g h).1
  obtain ⟨s,_,_⟩ := Epoch.Schedule.padded u g
  have j : stake p ≤ stake (Epoch.Schedule.pad n) :=
    Nat.mul_le_mul s (Nat.add_le_add_right (Nat.log_mono_right s) _)
  have v := ((target_low y.kit.pos (Epoch.Schedule.pad n)).2.trans
    (scale_bounds y.kit.pos _).1).trans_eq
    ((y.capacity n G).trans (Format.capacity ..)).symm
  have a := (Nat.mul_le_mul_left _ f).trans_eq t.lines
  refine ⟨?_,?_,t.high,?_,by omega⟩
  · rw [y.capacity,Format.capacity]
    exact scale_even y.kit.pos _
  · rw [y.capacity]
    exact (Nat.le_add_right ..).trans (height_extra ..)
  have m := Nat.mul_le_mul_left (2*(y.setting n G).area.trail) (min_le_left G (p+1))
  rw [mul_left_comm _ 8] at a
  conv_rhs at m => rw [mul_assoc 2]
  omega

end Blueprint

end
end FastLDMI.Blocking.Tree.Tier.Wide
