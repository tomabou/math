import FastLDMI.Blocking.Pipe.Tier.CircuitCompile

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
open Lite.Wire
noncomputable section
set_option synthInstance.maxSize 1800

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}
    {u : Strip d K} {out : z.Log y.live} {r s n : ℕ}


theorem build_prices (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (z : BandInput d V W D K) (y : Prepared d D K) :
    setup (preparedZone z y) (slotRoom h short) ≤ 10^11*d.capacity ∧
      price (slotRoom h short) ≤ 10^10*d.side := by
  have v := (slotRoom h short).covers
  change (preparedZone z y).dex.len + 1 ≤ 2048*d.side*d.levels at v
  rw [Nat.mul_assoc,h.slabs] at v
  have r : (preparedZone z y).dia.len = d.capacity := by
    rw [Axis.length_eq,Fintype.card_fin]
  have t : (slotRoom h short).term = 2048*d.side := rfl
  have a := h.localPos.trans_le (h.rank.trans h.high)
  have b := (Nat.le_mul_of_pos_right d.side h.top).trans h.slabs.le
  have e := Nat.pos_of_mul_pos_right (h.slabs.symm ▸ a : 0 < d.side*d.levels)
  simp only [setup,price,Lite.Wire.rate,t,r]
  constructor <;> omega

theorem build_allowance (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side)
    (z : BandInput d V W D K) (y : Prepared d D K)
    (v : n ≤ 50000*Fuel.units d r s) :
    1+134*n ≤ 10^11*Fuel.units d r s ∧
      allowance (preparedZone z y) (slotRoom h short) (blocks y).length n ≤
        10^21*d.capacity*Fuel.demand d r s := by
  obtain ⟨f,t⟩ := build_prices h short z y
  obtain ⟨a,b,c,e⟩ := Fuel.limits (roots:=r) (requests:=s) h
  have w := (Fuel.depth_le h).trans b
  have m : (blocks y).length + 1 ≤ 2*Fuel.demand d r s := by
    rw [blocks,Bank.rows_length];omega
  have j := Nat.mul_le_mul (Nat.mul_le_mul_left 2 f) m
  have l := Nat.mul_le_mul t v
  have z₀ : d.side*Fuel.units d r s = d.capacity*Fuel.demand d r s := by
    rw [Fuel.units,←Nat.mul_assoc,h.slabs]
  have g : 1 ≤ d.side := Nat.pos_of_mul_pos_right
    (h.slabs.symm ▸ h.localPos.trans_le (h.rank.trans h.high) : 0 < d.side*d.levels)
  have p := Nat.le_mul_of_pos_left (Fuel.units d r s) g
  simp only [Lite.Wire.allowance,Nat.mul_assoc,Nat.mul_left_comm d.side 50000,
    Nat.mul_left_comm d.capacity 2,z₀] at j l p ⊢
  constructor <;> omega


end BandInput.Swift
end
end FastLDMI.Blocking.Tree

