import FastLDMI.Blocking.Pipe.Tier.WideBlueprint

/-! Integer rounding and grid lookup with no logarithms or real powers at run time. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

namespace Blueprint
variable {y : Blueprint}

def launch (y : Blueprint) (n G : ℕ) :=
  let p := 64*n-1
  let D := 12*y.kit.depth
  let a := Curve.coarse D (p+1) (p+1)
  let u := 8*(p+1)*(D*a.value+1)
  let c := Curve.coarse D u u
  let b := 2*c.value
  let t := MM.Bank.repeated b 6
  let j := MM.Bank.seek (7*y.steps) (8*G) 1 t.value
  let q := assemble (y.menu j.value) b y.steps j.value.val
  Result.mk q.value (fields 5+fields 3+4*arith1+callWith 3+a.cost+4*arith1+callWith 3+c.cost+
    arith1+callWith 2+t.cost+2*arith1+callWith 4+j.cost+fetch1+callWith 4+q.cost+produce 1)

theorem launch_eq (y : Blueprint) (n G : ℕ) :
    (y.launch n G).value = y.setting n G := by
  simp only [launch,MM.Bank.repeated_eq,assemble_value]
  rfl

theorem launch_cost (y : Blueprint) (n G : ℕ) :
    (y.launch n G).cost ≤ setup y.kit (Epoch.Schedule.pad n) (64*G)+23000*y.steps+1000 := by
  have t := MM.Bank.seek_cost (7*y.steps) (8*G) 1 (y.base n ^ 6)
  have e := (y.key n G).value.isLt
  have m := assemble_cost (y.menu (y.key n G).value) (y.base n) (Nat.le_of_lt_succ e)
  unfold key base Format.scale nextBase Format.target initBase Epoch.Schedule.pad at m
  unfold base Format.scale nextBase Format.target initBase Epoch.Schedule.pad at t
  simp only [launch,MM.Bank.repeated_eq,setup,configure,Epoch.Schedule.pad,fields,
    callWith,sendArgs,produce,returnArgs,fetch1,store1,pass1,arith1,test1]
  omega

theorem hits (y : Blueprint) (p : 0 < G) (t : G^40 ≤ n^7) :
    8*G ≤ (y.setting n G).area.successes ∧
    (y.setting n G).area.successes ≤ (y.base n)^6*(8*G) := by
  have u := MM.Bank.seek_spec _ _ _ _ (y.enough t)
  let j := (y.key n G).value.val
  have q : 8*G ≤ (y.base n ^ 6)^j := by simpa only [one_mul] using u.1
  change 8*G ≤ (y.base n)^(6*j) ∧ (y.base n)^(6*j) ≤ _
  rw [pow_mul]
  refine ⟨q,?_⟩
  by_cases h : 0 < j
  · have v : (y.base n ^ 6)^(j-1) < 8*G := by simpa only [one_mul] using u.2 h
    rw [←Nat.sub_add_cancel h,pow_succ']
    exact Nat.mul_le_mul_left _ v.le
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h),pow_zero]
  exact Nat.mul_pos (pow_pos (y.base_pos n) _) (Nat.mul_pos (by decide) p)

end Blueprint

end Wide

end
end FastLDMI.Blocking.Tree.Tier
