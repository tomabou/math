import FastLDMI.Blocking.Pipe.Tier.LiteBuilder
import FastLDMI.Blocking.Pipe.Tier.LiteRegistry

/-! Both direct address spaces fit the same prepaid interval. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

theorem rowSorted (n : ℕ) : Lite.Sorted (numericOrder n) := by
  have h := RestorePlan.numeric_sorted n
  unfold RestorePlan.SortedRows RestorePlan.highToLow at h
  rw [List.pairwise_reverse] at h
  exact h

def budgetRoom (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (n : ℕ) (l : n + 1 ≤ 2048*d.capacity) : Lite.Room (numericOrder n) where
  term := 2048*d.side
  interval := d.levels
  positive := h.top
  covers := by rw [mul_assoc,h.slabs,Axis.length_eq,Fintype.card_fin];exact l
  short := by
    have t := Nat.le_mul_of_pos_left d.levels h.top
    have r := h.top
    rw [add_mul,mul_add,one_mul,mul_one]
    omega
  sorted := rowSorted _

def rowRoom (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) :
    Lite.Room (numericOrder d.capacity) :=
  budgetRoom h short _ (by
    have e := h.localPos.trans_le (h.rank.trans h.high)
    omega)

def slotRoom (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) :
    Lite.Room (Bank.order (Fintype.card (Index d)) (Fuel.store d.capacity)) :=
  budgetRoom h short (Bank.size (Fintype.card (Index d)) (Fuel.store d.capacity)) (by
    have e := h.localPos.trans_le (h.rank.trans h.high)
    rw [Bank.size_eq,Fuel.store]
    simp only [Index,Fintype.card_fin]
    omega)

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

