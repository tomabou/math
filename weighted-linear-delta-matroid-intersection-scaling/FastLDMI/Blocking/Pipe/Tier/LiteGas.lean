import FastLDMI.Blocking.Pipe.Tier.LiteOutcome
import FastLDMI.Blocking.Pipe.Tier.LiteRooms

/-! Full pulses and source emissions have an amortized count independent of the number of live slabs. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {r s j n : ℕ} {b : Spool.Bill (Index d)}

theorem gas (h : Curve.Balanced d)
    (a : b.ticks ≤ 24000*Fuel.units d r s + 2*s+4*s)
    (e : b.full ≤ 100*(2*r+2*s+d.levels)) (c : b.columns.card ≤ r)
    (m : n ≤ serialBudget (2*r+2*s+d.levels)) :
    totalGas d.levels d.trail (7*d.levels+3) (Lite.markTime b n) ≤
      50000*Fuel.units d r s := by
  obtain ⟨f,k,u,v⟩ := Fuel.limits (roots:=r) (requests:=s) h
  have t : s ≤ Fuel.demand d r s := by unfold Fuel.demand;omega
  have z := Fuel.depth_le h
  have g := h.top.trans_le z
  have p := Nat.mul_le_mul_left d.levels
    (show b.full+n + b.columns.card ≤ 300*Fuel.demand d r s by
      unfold Fuel.demand;unfold serialBudget at m;omega)
  have y := Nat.mul_le_mul_left d.levels
    (show d.trail + 2*d.levels ≤ 3*Fuel.demand d r s by omega)
  rw [mul_left_comm d.levels 300] at p
  rw [mul_left_comm d.levels 3] at y
  simp only [totalGas,Spool.Bill.gas,Lite.markTime,sdiff_empty,Spool.slack,add_mul,mul_assoc]
  unfold Fuel.units at *
  omega

theorem more {l : Ledger (Index d) D} (h : Regulated d.levels d.trail (7*d.levels+3) n l)
    (v : n ≤ j) : Regulated d.levels d.trail (7*d.levels+3) j l :=
  ⟨h.volume.trans v,h.sends.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right v _)),h.valid⟩

theorem work (h : totalGas d.levels d.trail (7*d.levels+3) b ≤ j) :
    Lite.Flow.units d.levels b ≤ j :=
  (Lite.Flow.room _ _ ∅).trans ((Nat.le_add_right ..).trans h)

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

