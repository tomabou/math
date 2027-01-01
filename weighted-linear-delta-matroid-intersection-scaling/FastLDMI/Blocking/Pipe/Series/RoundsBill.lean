import FastLDMI.Blocking.Pipe.Series.RouteBill

/-! A common integer denominator for diagonal maintenance and the adaptive column service. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Fuel
variable {p requests roots ticks names extra depth limit gas W num runs : ℕ}

def tariff (d : Curve.Sizes) (x : Curve.Schedule) (C : ℕ) :=
  searches d.capacity * columnCost x C

theorem levy (h : Numeric.Rates x C d) :
    d.capacity*d.bulk ≤ tariff d x C := h.columns.area.trans
  (Nat.le_mul_of_pos_left _ (search_pos _))

theorem pickup (h : Numeric.Rates x C d) :
    d.bulk ≤ tariff d x C :=
  (Nat.le_mul_of_pos_left _ (positive_capacity h.shape)).trans (levy h)

theorem service (h : Numeric.Rates x C d)
    (b : gas ≤ 25000*units d roots requests)
    (r : n*d.bulk*d.levels ≤ searches d.capacity*(2500000*columnCost x C*(gas+d.trail)) +
      5*d.bulk*d.levels) :
    n*d.bulk ≤ 64000000000*(tariff d x C*demand d roots requests) := by
  obtain ⟨p,e,u,_⟩ := limits (roots:=roots) (requests:=requests) h.shape
  have y : gas+d.trail ≤ 25001*(d.levels*demand d roots requests) := by unfold units at *;omega
  have w := Nat.mul_le_mul_left (searches d.capacity) (Nat.mul_le_mul_left
    (2500000*columnCost x C) y)
  have s := Nat.mul_le_mul_right d.levels ((pickup h).trans
    (Nat.le_mul_of_pos_right (tariff d x C) p))
  apply (Nat.mul_le_mul_right_iff h.shape.top).mp
  unfold tariff at s ⊢
  ring_nf at r s w ⊢
  omega

theorem post (h : Numeric.Rates x C d)
    (u : n*d.bulk ≤ 226000*columnCost x C*(m+d.bulk)) :
    n*d.bulk ≤ 226000*tariff d x C*(m+d.trail) := by
  refine u.trans ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (search_pos _)))
    (Nat.add_le_add_left (bulk_le h.shape) _)

theorem tariff_total (h : Numeric.Rates x C d) (a : n*d.bulk ≤ tariff d x C*(m*d.capacity)) :
    n ≤ searches d.capacity * account x C * m := by
  apply (Nat.mul_le_mul_right_iff h.shape.positive).mp
  refine a.trans (le_of_eq ?_)
  unfold tariff
  rw [←h.area,←h.columnPay]
  ring

end Fuel

end
end FastLDMI.Blocking.Tree
