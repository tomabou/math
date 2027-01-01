import FastLDMI.Blocking.Pipe.Tier.WideGrid

/-! For any ex post bound on the width of the active factor, certify the two kinds of rectangular queries.  The algorithm uses only the dimensions and the factor itself. -/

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

namespace Slots

def columns (z : Slots) := Processor.split z.seeds.columns z.grain
def pointers (z : Slots) := Processor.split z.seeds.pointers z.grain

def spread (z : Slots) (C k : ℕ) := (k/z.grain+1)*(400*C)

def columnFee (z : Slots) (C k : ℕ) :=
  z.spread C k * (z.area.capacity*z.area.bulk*z.speed)

def pointerFee (z : Slots) (C k : ℕ) :=
  z.spread C k * (z.area.trail*z.area.group*z.speed)

structure Licensed (z : Slots) (C : ℕ) : Prop extends Capacity z where
  fixed : 0 < C
  large : ∀ k, Coupon z.columns z.base z.area.capacity z.area.bulk k (z.columnFee C k)
  smallJobs : ∀ k, Coupon z.pointers z.base z.area.trail z.area.group k (z.pointerFee C k)

end Slots

theorem licensed {s : Curve.PairSeed} (p : 0 < b) (h : j ≤ 7*r)
    (a : PairOK r j s C) :
    (grid s b r j).Licensed ((C+2000)*b) := by
  refine ⟨capacity s p h,by positivity,?_,?_⟩
  · intro k
    have q := enough_rule (by constructor <;> omega) a.columns p
    have e : b^(120*r+3*j) ≤ (C+2000)*b^(240*r+(240*r-14*j)+3*j+1) :=
      (Nat.pow_le_pow_right p (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have u := q.many (by positivity) e (by positivity) k
    simp only [Slots.columns,Slots.columnFee,Slots.spread,grid]
    refine u.increase (le_of_eq ?_)
    rw [pow_succ,pow_add,pow_add]
    ring
  intro k
  have q := enough_rule (by constructor <;> omega) a.pointers p
  have e : b^(120*r+3*j) ≤ (C+2000)*b^((240*r-6*j)+(240*r-10*j)+3*j+1) :=
    (Nat.pow_le_pow_right p (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have u := q.many (by positivity) e (by positivity) k
  simp only [Slots.pointers,Slots.pointerFee,Slots.spread,grid]
  refine u.increase (le_of_eq ?_)
  rw [pow_succ,pow_add,pow_add]
  ring

end Wide

end
end FastLDMI.Blocking.Tree.Tier
