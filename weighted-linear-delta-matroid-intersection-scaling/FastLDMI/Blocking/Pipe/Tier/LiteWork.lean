import FastLDMI.Blocking.Pipe.Tier.LitePayments

/-! One search, including packing of every supplied operand and preparing the retained answer. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {r s n g : ℕ} {b : Spool.Bill (Index d)}

theorem cpu (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (v : totalGas d.levels d.trail (7*d.levels+3) b ≤ 50000*Fuel.units d r s)
    (z : BandInput d V W D K) (y : Prepared d D K) (k : n ≤ d.capacity) :
    Lite.Station.computation (preparedZone z y) (slotRoom h short) n d.levels d.trail
      (totalGas d.levels d.trail (7*d.levels+3) b) b ≤
      10000000000000000 * searches d.capacity * labor d r s := by
  obtain ⟨a,p,_,_⟩ := facts (r:=r) (s:=s) h
  have x := forward_time h v k
  have t := Nat.mul_le_mul (Fuel.search_mono k) (trial_time h short v z y)
  have u := playback_time h (work v)
  have m := Nat.mul_le_mul_left (d.levels+1) (memory h z y).1
  rw [mul_left_comm] at m
  have e := startup (r:=r) (s:=s) h
  have i := Nat.le_mul_of_pos_left (labor d r s) (Fuel.search_pos d.capacity)
  have y₀ : 4*arith1 + Lite.Station.receiptCost ≤ 1000 := by decide
  simp only [Lite.Station.computation,Axis.length_eq,Index,Fintype.card_fin]
  change forwardWork (2048*d.side) d.capacity n d.levels d.trail _ + _ +
    (5 + searches n * Lite.Station.trialBudget (preparedZone z y) (slotRoom h short) _ _ _) +
    _ + _ + Lite.Station.playbackBudget (2048*d.side) d.levels (Lite.Flow.units d.levels b) +
    _ ≤ _
  rw [Nat.mul_left_comm (searches d.capacity)] at x t
  rw [Nat.mul_left_comm (d.levels+1),mul_assoc 10000000000000000]
  omega

theorem preparation (h : Curve.Balanced d) :
    (d.levels+1)*(800*memoryWidth d.capacity (Fuel.store d.capacity)) + 60 ≤
      1000000 * labor d r s := by
  have e := startup (r:=r) (s:=s) h
  have a := positive_capacity h
  have p : memoryWidth d.capacity (Fuel.store d.capacity) ≤ 300*d.capacity := by
    unfold memoryWidth Fuel.store;omega
  have m := Nat.mul_le_mul_left (d.levels+1) p
  rw [mul_left_comm] at m ⊢
  have t := (facts (r:=r) (s:=s) h).1
  omega

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

