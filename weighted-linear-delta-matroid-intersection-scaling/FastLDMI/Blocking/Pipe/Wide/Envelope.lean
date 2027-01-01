import FastLDMI.Blocking.Pipe.Wide.Embedded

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

def bound (y : Blueprint) (C n : ℕ) := envelope y.kit.depth (C+2000) (pad n)

structure Within (edge : Slots) (C k e n m w : ℕ) : Prop where
  pos : 0 < e
  active : 0 < w
  area : edge.area.capacity+1 ≤ e*n
  root : edge.root ≤ e*m
  speed : edge.speed ≤ e^3*w
  price : C ≤ e
  height : k+1 ≤ e
  searches : Scalar.searches edge.area.capacity ≤ e

theorem fit (a : y.Valid C L) (h : G^40 ≤ n^7)
    (g : 0 < G) (l : G ≤ n) (r : n ≤ m^2) (t : G ≤ w^2) :
    Within (y.setting n G) (y.price C n) (height y.kit n) (y.bound C n) (64*n) (8*m) (8*w) := by
  have b := (padded (show 0+1 ≤ n by omega) g)
  have u := (enlarge a.global (Nat.le_add_right C 2000)).rates
  have f := fits u b.2.1.le (inflate r) b.2.2 (inflate t)
  have q := (wallet a n G).royalties
  refine ⟨f.pos,f.bound,?_,?_,?_,(Nat.le_add_right ..).trans f.price,
    (Nat.le_succ _).trans f.height,?_⟩
  · rw [y.capacity];exact f.area
  · rw [← Nat.mul_self_le_mul_self_iff,q.depth,y.capacity,← (exactRanks ..).half]
    exact Nat.mul_self_le_mul_self f.root
  · apply Nat.mul_self_le_mul_self_iff.mp
    rw [q.rate,←sq,mul_pow,←pow_mul]
    refine (y.hits g h).2.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (show y.base n ≤ y.bound C n by
      simpa only [Format.base] using f.coarse) _) ?_)
    rw [mul_pow]
    omega
  rw [y.capacity]
  exact f.searches

end Blueprint

end
end FastLDMI.Blocking.Tree.Tier.Wide
