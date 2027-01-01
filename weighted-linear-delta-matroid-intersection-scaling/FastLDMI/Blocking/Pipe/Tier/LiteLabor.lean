import FastLDMI.Blocking.Pipe.Tier.LiteGas

/-! The basic unit here is one full column for each badged root, each offer actually examined and each unit of the public trail. -/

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

def labor (d : Curve.Sizes) (r s : ℕ) := d.capacity * Fuel.demand d r s

theorem band (h : Curve.Balanced d) :
    d.side * Fuel.units d r s = labor d r s := by
  unfold labor Fuel.units
  rw [←mul_assoc,h.slabs]

theorem facts (h : Curve.Balanced d) :
    0 < labor d r s ∧ d.capacity ≤ labor d r s ∧
    d.levels ≤ labor d r s ∧ Fuel.units d r s ≤ labor d r s := by
  obtain ⟨v,_,_,k⟩ := Fuel.limits (roots:=r) (requests:=s) h
  have u : Fuel.units d r s ≤ labor d r s := by
    rw [←band h]
    exact Nat.le_mul_of_pos_left _ (Mosaic.side_pos h)
  exact ⟨h.top.trans_le (k.trans u),Nat.le_mul_of_pos_right _ v,k.trans u,u⟩

theorem startup (h : Curve.Balanced d) :
    (d.levels+1)*d.capacity ≤ 2*labor d r s := by
  obtain ⟨a,j,_,_⟩ := Fuel.limits (roots:=r) (requests:=s) h
  have b := Fuel.depth_le h
  unfold labor
  rw [mul_comm d.capacity,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem memory (h : Curve.Balanced d) (z : BandInput d V W D K) (y : Prepared d D K) :
    Lite.Station.cells (preparedZone z y) ≤ 300*d.capacity ∧
    memoryWidth d.capacity (Fuel.store d.capacity) ≤ 300*d.capacity := by
  have t := positive_capacity h
  unfold Lite.Station.cells memoryWidth
  rw [Axis.length_eq,Axis.length_eq,Fintype.card_fin,Bank.size_eq]
  simp only [Index,Fintype.card_fin,Fuel.store]
  omega

theorem test_time (h : Curve.Balanced d) (v : g ≤ 50000*Fuel.units d r s)
    (k : n ≤ d.capacity) :
    testCharge (2048*d.side) d.capacity n d.trail (7*d.levels+3) g ≤
      2000000000000000 * labor d r s := by
  have a := Mosaic.side_pos h
  have e : Scalar.rate (2048*d.side) ≤ 300000000*d.side := by
    unfold Scalar.rate pumpUnit;omega
  obtain ⟨f,p,t,_⟩ := Fuel.limits (roots:=r) (requests:=s) h
  have z := Fuel.calls (gas:=g) h
  have m : g + 2*maxCalls d.trail (7*d.levels+3) g + 1 ≤
      1100000*Fuel.units d r s := by omega
  have x := Nat.mul_le_mul m e
  rw [mul_mul_mul_comm,mul_comm (Fuel.units d r s),band h] at x
  obtain ⟨i,j,_⟩ := facts (r:=r) (s:=s) h
  have w : searchStep ≤ 100 := by decide
  unfold testCharge runBound perTest
  omega

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

