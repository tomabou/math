import FastLDMI.Blocking.Pipe.Scalar.FreshFinal

/-! DP5 at the actual slab sizes. The number of chargeable integer slots absorbs the last partial shipment at each send. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

theorem balanced_work (h : Curve.Balanced d) :
    d.bulk*d.levels*d.levels = d.trail := by rw [h.batch,h.grouped]

theorem ready_pay (h : Curve.Balanced d) :
    d.bulk*d.levels ≤ d.trail :=
  (Nat.le_mul_of_pos_right _ h.top).trans (balanced_work h).le

theorem positive_trail (h : Curve.Balanced d) : 0 < d.trail :=
  (Nat.mul_pos h.positive h.top).trans_le (ready_pay h)

theorem positive_capacity (h : Curve.Balanced d) : 0 < d.capacity := by
  rw [←h.lines];exact Nat.mul_pos (positive_trail h) h.successesPos

theorem volume [LinearOrder I] (h : Curve.Balanced d) {l : Ledger I D} {gas : ℕ}
    (v : Regulated d.levels d.trail (7*d.levels+3) gas l) :
    (l.size+l.count*d.bulk)*d.levels ≤ 11*(gas+d.trail) := by
  have s : l.count*d.trail ≤ 10*d.levels*(gas+d.trail) := v.sends.trans
    (Nat.mul_le_mul_right _ (by have := h.top;omega))
  conv_lhs at s => rw [← balanced_work h,← Nat.mul_assoc,← Nat.mul_assoc]
  rw [Nat.mul_right_comm 10] at s
  have a := (Nat.mul_le_mul_right_iff h.top).mp s
  rw [Nat.add_mul,Nat.mul_comm l.size]
  have b := v.volume
  rw [Nat.mul_assoc l.count] at a
  rw [Nat.mul_assoc l.count]
  omega

def prepare (K : Type) [Field K] (n : ℕ) :=
  let r := tabulate (Bound.given n) fun _ => Result.mk (0 : K) fetch1
  let v := tabulate (Bound.given n) fun _ => Result.mk r.value fetch1
  Result.mk v.value (callWith 1+r.cost+callWith 2+v.cost+produce 1)

theorem prepare_cost (n : ℕ) :
    (prepare K n).cost ≤ 30*(n+1) := by
  simp only [prepare,MM.tabulate_uniform,MM.loopCost]
  scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
