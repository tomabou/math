import FastLDMI.Blocking.Pipe.Tier.WideAmend

/-! A one-success allowance covering global factor setup and the sum of the costs of the individual diagonal blocks. -/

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

def grantOne (z : Slots) (C k : ℕ) :=
  C*(z.area.levels*(z.area.side*z.area.side) + z.area.side*z.panel*k)

theorem lane (e : Capacity z) (h : Curve.Balanced z.area) :
    z.speed ≤ z.area.levels := by
  apply (Nat.mul_self_le_mul_self_iff).mp
  rw [e.rate]
  apply (Nat.mul_self_le_mul_self_iff).mp
  rw [←e.scale]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h.top)

theorem thick (e : Capacity z) (h : Curve.Balanced z.area) :
    z.area.capacity*z.fourth ≤ z.area.side*z.panel := by
  apply (Nat.mul_le_mul_right_iff h.successesPos).mp
  rw [mul_comm z.area.side z.panel,e.product,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ e.limit).trans_eq e.small)

theorem small_pos (e : Capacity z) (h : Curve.Balanced z.area) :
    0 < z.fourth := h.successesPos.trans_le e.limit

theorem work_le (e : Capacity z) (h : Curve.Balanced z.area) (C k : ℕ) :
    C*(z.area.capacity*z.fourth*k) ≤ z.grantOne C k :=
  Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (thick e h)).trans (Nat.le_add_left ..))

theorem allowance (e : Capacity z) (h : Curve.Balanced z.area) (C k : ℕ) :
    z.grantOne C k*z.area.successes ≤
    C*(z.area.capacity*z.area.capacity*z.speed+z.area.capacity*z.root*k) := by
  unfold grantOne
  rw [mul_assoc,add_mul,mul_right_comm (z.area.side*z.panel),mul_comm z.area.side z.panel,e.product]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  rw [←h.slabs,←e.rate]
  have w := Nat.mul_le_mul_left (z.area.levels*z.area.side*z.area.side*z.speed) (lane e h)
  ring_nf at w ⊢
  exact w

theorem grantOne_mono {w : ℕ} (e : k ≤ w) (z : Slots) (C : ℕ) :
    z.grantOne C k ≤ z.grantOne C w :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _)

end Slots

end Wide

end
end FastLDMI.Blocking.Tree.Tier
