import FastLDMI.Blocking.Pipe.Tier.LiteWork

/-! Combine front, trace translation and color reconstruction in the advertised units. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}

variable {r s n g b c t u x p : ℕ}

theorem orientation (h : Curve.Balanced d)
    (a : u ≤ 10000000000000000 * searches d.capacity * labor d r s)
    (e : x ≤ (d.levels+1)*(800*memoryWidth d.capacity (Fuel.store d.capacity))) :
    256 * (u+x+60) ≤ 10^20*searches d.capacity * labor d r s := by
  have k := preparation (r:=r) (s:=s) h
  have i := Nat.le_mul_of_pos_left (labor d r s) (Fuel.search_pos d.capacity)
  rw [mul_assoc 10000000000000000] at a
  rw [mul_assoc]
  omega

theorem combined (h : Curve.Balanced d)
    (a : u ≤ 10^20*searches d.capacity * labor d r s)
    (m : n ≤ 10^11*Fuel.units d r s)
    (e : b ≤ 10^21*d.capacity*Fuel.demand d r s)
    (f : c ≤ 10^9*(d.side*n+d.capacity*(d.levels+p))) :
    u+b+c+200 ≤ charges d r s p := by
  obtain ⟨t,_,_,_⟩ := facts (r:=r) (s:=s) h
  have j := Nat.mul_le_mul_left d.side m
  rw [mul_left_comm d.side,band h] at j
  have i := Nat.le_mul_of_pos_left (labor d r s+d.capacity*p) (Fuel.search_pos d.capacity)
  have q := Nat.mul_le_mul_left (searches d.capacity) (Nat.le_add_right (labor d r s) (d.capacity*p))
  have k := Fuel.depth_le h
  have l := (Fuel.limits (roots:=r) (requests:=s) h).2.1
  have y : d.capacity*d.levels ≤ labor d r s := Nat.mul_le_mul_left _ (k.trans l)
  rw [mul_assoc] at a e
  rw [mul_add d.capacity] at f
  unfold charges
  rw [mul_assoc _ d.capacity, mul_add d.capacity, mul_assoc]
  unfold labor at *
  omega

end BandInput.Swift
end
end FastLDMI.Blocking.Tree

