import FastLDMI.Blocking.Pipe.Tier.WideCoupons

/-! Cancellation of the width factors in the extended schedule. -/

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
variable {z : Slots}

def fund (z : Slots) (C k : ℕ) :=
  400*C*(z.area.capacity*z.area.capacity*z.speed+z.area.capacity*z.root*k)

theorem root_pos (e : Capacity z) (h : 0 < z.area.capacity) : 0 < z.root :=
  Nat.pos_of_mul_pos_left (h.trans_le e.depth.ge)

theorem speed_pos (e : Capacity z) (h : Curve.Balanced z.area) : 0 < z.speed :=
  Nat.pos_of_mul_pos_left (h.successesPos.trans_le e.rate.ge)

theorem grant (e : Capacity z) (C k : ℕ) :
    z.spread C k * (z.area.capacity*z.area.capacity*z.speed) ≤ z.fund C k := by
  have h := Nat.mul_le_mul_left (400*C*z.area.capacity*z.root)
    (Nat.div_mul_le_self k z.grain)
  rw [e.inner] at h
  unfold spread fund
  conv_lhs => arg 2;arg 1;arg 2;rw [←e.depth]
  conv_rhs => arg 2;arg 1;arg 1;arg 2;rw [←e.depth]
  conv_lhs => arg 1;arg 1;arg 1;arg 2;rw [e.inner]
  ring_nf at h ⊢
  omega

theorem columns_paid (e : Capacity z) (h : Curve.Balanced z.area) (C k : ℕ) :
    columnCalls z.area * z.columnFee C k ≤ z.fund C k := by
  refine le_trans (le_of_eq ?_) (grant e C k)
  have a : z.area.bulk * columnCalls z.area = z.area.capacity := by
    unfold columnCalls
    rw [←h.lines,←h.grouped,←h.batch]
    ring
  unfold columnFee
  conv_rhs => arg 2;arg 1;arg 2;rw [←a]
  ring

theorem pointers_paid (e : Capacity z) (h : Curve.Balanced z.area) (C k : ℕ) :
    checkCalls z.area * z.pointerFee C k ≤ z.fund C k := by
  refine le_trans (le_of_eq ?_) (grant e C k)
  unfold pointerFee checkCalls
  rw [←h.lines,←h.grouped]
  ring

theorem columns_needed (h : Curve.Balanced z.area) (e : z.Licensed C) (k : ℕ) :
    z.area.capacity*z.area.bulk*z.speed ≤ z.columnFee C k :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) e.fixed))

theorem pointers_needed (h : Curve.Balanced z.area) (e : z.Licensed C) (k : ℕ) :
    z.area.trail*z.area.group*z.speed ≤ z.pointerFee C k :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) e.fixed))

end Slots

end Wide

end
end FastLDMI.Blocking.Tree.Tier
