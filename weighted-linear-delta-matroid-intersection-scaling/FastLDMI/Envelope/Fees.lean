import FastLDMI.Numeric.Entry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Basic

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
noncomputable section

variable {n d x y m u α M f b e q N W r k : ℕ} {ε δ A : ℝ}

/-! # Absorbing entry and dispatch costs

The estimates apply to the clock `totalBound` proved by the numerical
driver. The number of digits and the number of iterations in a digit
are inherited from that proof.
-/

structure Rates (d M f α b e q u : ℕ) : Prop where
  pos : 0 < d
  root : 0 < M
  size : M^2 ≤ 4*d
  base : 0 < f
  factor : f ≤ u
  unit : α ≤ u
  build : b ≤ u*d^2*M
  extract : e ≤ u*d^2*M
  query : q ≤ u*d^2*M

def bundle (u d M : ℕ) := u^2*(bits d)^2*d^2*M

namespace Rates
variable (a : Rates d M f α b e q u)
include a

theorem paid : 0 < u := a.base.trans_le a.factor

theorem linear : u*d^2*M ≤ bundle u d M := by
  have i : u ≤ u^2*(bits d)^2 :=
    (show u ≤ u^2 by rw [sq];exact Nat.le_mul_of_pos_right u a.paid).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (bits_pos d)))
  exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ i)

theorem dim : d^2 ≤ bundle u d M := by
  exact (Nat.le_mul_of_pos_left _ a.paid).trans
    ((Nat.le_mul_of_pos_right _ a.root).trans a.linear)

theorem one : 1 ≤ bundle u d M := (Nat.pow_pos a.pos).trans_le a.dim

theorem digit : Engine.digitCost d M f α ≤ 300000000000000000*bundle u d M := by
  have i : 190000 + 2*α ≤ 190002*u := by
    have := a.unit;have := a.paid;omega
  have j := (volume_le d a.base).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ a.factor))
  unfold Engine.digitCost
  apply le_trans (Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ (Nat.mul_le_mul i j)))
  rw [show 190002*u*(1500000000000*u*(bits d)^2)*d^2*M =
    285003000000000000*bundle u d M by unfold bundle;ring]
  exact Nat.mul_le_mul_right _ (by decide)

theorem stage : stageCost d M f α b e q + 1024*d ≤ 10^18*bundle u d M := by
  have i := a.one
  have j := a.dim
  have k : d ≤ bundle u d M := (Nat.le_self_pow (by decide) _).trans j
  have l := a.build.trans a.linear
  have m := a.extract.trans a.linear
  have n := a.query.trans a.linear
  have h := a.digit
  rw [stageCost,Entry.StorageOps.cost_eq]
  norm_num
  omega
end Rates

theorem digits (p : 0 < d) (W : ℕ) :
    horizon d W + 1 ≤ 19 * (bits d * bits (W+1)) := by
  have i := Nat.le_mul_of_pos_right (bits d) (bits_pos (W+1))
  have j := Nat.le_mul_of_pos_left (bits (W+1)) (bits_pos d)
  have k := bits_pos d
  have l := horizon_small (W := W) p
  omega

def raw (d M u W : ℕ) :=
  (10^20+totalCost) * u^2*(bits d)^3*d^2*M*bits (W+1)

theorem Rates.total (a : Rates d M f α b e q u) (z : N ≤ d) (W : ℕ) :
    totalBound N W d M f α b e q ≤ raw d M u W := by
  let x := bits d * bits (W+1)
  let y := bundle u d M
  have p : 0 < x := Nat.mul_pos (bits_pos d) (bits_pos _)
  have t : 1 ≤ x*y := a.one.trans (Nat.le_mul_of_pos_left _ p)
  have j : N^2 ≤ x*y :=
    (Nat.pow_le_pow_left z _).trans (a.dim.trans (Nat.le_mul_of_pos_left _ p))
  have g := Nat.mul_le_mul (digits a.pos W) a.stage
  rw [show 19*(bits d*bits (W+1))*(10^18*bundle u d M) = 19000000000000000000*(x*y)
    by unfold x y;ring] at g
  have l := Nat.mul_le_mul_left totalCost j
  rw [totalBound,driverCost,show raw d M u W = (10^20+totalCost)*(x*y)
    by unfold x y raw bundle;ring,Nat.add_mul (10^20) totalCost]
  norm_num
  omega

end
end FastLDMI.Envelope
