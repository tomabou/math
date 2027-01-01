import FastLDMI.Blocking.Pipe.Tier.LiteLabor

/-! Bounds for each adaptive trial, the cached playback and the billed CPU work of the complete forward pass. -/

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

theorem forward_time (h : Curve.Balanced d) (v : g ≤ 50000*Fuel.units d r s)
    (k : n ≤ d.capacity) :
    forwardWork (2048*d.side) d.capacity n d.levels d.trail g ≤
      searches d.capacity * (3000000000000000 * labor d r s) := by
  obtain ⟨a,p,l,_⟩ := facts (r:=r) (s:=s) h
  have z := Nat.mul_le_mul (Fuel.search_mono k) (test_time h v k)
  have i := Nat.le_mul_of_pos_left (labor d r s) (Fuel.search_pos d.capacity)
  have m : indexBudgetTime ≤ 100 := by decide
  have e : searchSetup ≤ 100 := by decide
  have t : searchDone ≤ 100 := by decide
  unfold forwardWork decisionBound
  rw [Nat.mul_left_comm (searches d.capacity)] at z ⊢
  omega

theorem playback_time (h : Curve.Balanced d) (v : g ≤ 50000*Fuel.units d r s) :
    Lite.Station.playbackBudget (2048*d.side) d.levels g ≤
      100000000000000 * labor d r s := by
  have p := Mosaic.side_pos h
  have e : 121000*(2048*d.side)+500 ≤ 300000000*d.side := by omega
  obtain ⟨a,_,k,u⟩ := Fuel.limits (roots:=r) (requests:=s) h
  have m : g+7*d.levels+4 ≤ 51000*Fuel.units d r s := by omega
  refine (Nat.mul_le_mul m e).trans ?_
  rw [mul_mul_mul_comm,mul_comm (Fuel.units d r s),band h]
  omega

theorem trial_time (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (v : g ≤ 50000*Fuel.units d r s) (z : BandInput d V W D K) (y : Prepared d D K) :
    Lite.Station.trialBudget (preparedZone z y) (slotRoom h short) d.levels d.trail g ≤
      100000000000 * labor d r s := by
  have m := Nat.mul_le_mul_left (d.levels+1) (memory h z y).1
  rw [mul_left_comm] at m
  have e := startup (r:=r) (s:=s) h
  have c := Fuel.calls (gas:=g) h
  obtain ⟨_,t,u,_⟩ := Fuel.limits (roots:=r) (requests:=s) h
  obtain ⟨a,_,_,j⟩ := facts (r:=r) (s:=s) h
  have x := Nat.mul_le_mul_left d.side v
  rw [mul_left_comm,band h] at x
  simp only [Lite.Station.trialBudget,slotRoom,budgetRoom]
  rw [mul_left_comm (d.levels+1),mul_mul_mul_comm 240,mul_comm g d.side]
  omega

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

