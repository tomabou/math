import FastLDMI.Blocking.Pipe.Series.Renew

/-! Basic inequalities for the exact integer dimensions used by each band. -/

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

def width (d : Curve.Sizes) := d.side*d.localRank

theorem positive (h : Curve.Balanced d) : 0 < width d :=
  Nat.mul_pos (Mosaic.side_pos h) h.localPos

theorem wide (h : Curve.Balanced d) : d.capacity ≤ width d :=
  h.slabs.ge.trans (Nat.mul_le_mul_left _ h.depth)

theorem bulk_le (h : Curve.Balanced d) : d.bulk ≤ d.trail :=
  (Nat.le_mul_of_pos_right _ h.top).trans (ready_pay h)

theorem depth_le (h : Curve.Balanced d) : d.levels ≤ d.trail :=
  (Nat.le_mul_of_pos_left _ h.positive).trans (ready_pay h)

theorem trail_le (h : Curve.Balanced d) : d.trail ≤ d.capacity :=
  (Nat.le_mul_of_pos_right _ h.successesPos).trans h.lines.le

theorem global_pos (h : Curve.Balanced d) : 0 < d.globalRank :=
  h.localPos.trans_le h.rank

theorem global_le (h : Curve.Balanced d) : d.globalRank ≤ d.capacity :=
  h.high

theorem small (h : Curve.Balanced d) (n : Curve.SquareRanks d) : d.globalRank ≤ d.localRank*d.trail := by
  apply (Nat.mul_le_mul_right_iff h.localPos).mp
  calc
    _ ≤ d.globalRank*d.globalRank := Nat.mul_le_mul_left _ h.rank
    _ = d.localRank*d.trail*d.localRank := by rw [n.half,←h.lines,←n.square];ring

theorem width_full (h : Curve.Balanced d) : width d*d.levels = d.capacity*d.localRank := by
  rw [width,Nat.mul_right_comm,h.slabs]

theorem dp6 (h : Numeric.Rates x C d) (e : 0 < x.base) :
    width d*d.levels*d.bulk ≤ columnCost x C := by
  apply (Nat.mul_le_mul_left_iff (show 0 < columnCalls d by
    by_contra! r;have y := h.area;rw [Nat.eq_zero_of_le_zero r,mul_zero] at y
    exact (positive_capacity h.shape).ne y)).mp
  rw [h.columnPay,width_full h.shape]
  calc
    _ = d.capacity*d.localRank*(d.bulk*columnCalls d) := by ring
    _ = d.capacity*d.capacity*d.localRank := by rw [h.area];ring
    _ ≤ _ := by
      unfold account
      rw [← h.ceiling]
      exact (Nat.le_mul_of_pos_right _ e).trans (Nat.le_mul_of_pos_left _ (by omega))

end Fuel

end
end FastLDMI.Blocking.Tree
