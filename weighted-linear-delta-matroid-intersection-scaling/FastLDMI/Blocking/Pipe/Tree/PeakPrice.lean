import FastLDMI.Blocking.Pipe.Tree.TrafficFee

/-! The number of terminals used by successful pivots fits in the first term of the advertised cost. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Boarding
namespace Format
variable {N n p m r C k b a G L w t i j u v e s H : ℕ}
   {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}
   {K : Type} [Field K] [DecidableEq K] {ε ξ η σ τ : ℝ}

variable {z : Kit}

theorem high_count (a : Curve.Balanced d) (b : Curve.SquareRanks d) (v : t ≤ d.successes) :
    d.globalRank*t ≤ d.capacity*d.localRank := by
  refine (Nat.mul_le_mul_left _ (v.trans_eq b.square.symm)).trans ?_
  rw [←mul_assoc,←b.half]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a.rank)

theorem terminal_price (a : Numeric.Rates x C d) (h : Fits d x C k e n m w)
    (v : t ≤ d.successes) :
    2000*C*(d.capacity*d.capacity*d.localRank) + costByLabel d C*(2*t) ≤
      42000*leading d e := by
  have t₀ := Nat.mul_le_mul_left (C*d.capacity) (high_count a.shape a.exactRanks v)
  have y : C*(d.capacity*d.capacity*d.localRank) ≤ leading d e := by
    rw [leading,pow_two,← mul_assoc C]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul (((Nat.le_add_right ..).trans h.price).trans (cube h.pos))
        (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
  unfold costByLabel
  ring_nf at t₀ y ⊢
  omega

theorem pair_price (h : Fits d x C k e n m w) :
    costByLabel d C*(u+u) ≤ 40000*(e^7*(n*m*u)) := by
  have p := (Nat.le_add_right ..).trans h.price
  have z := Nat.mul_le_mul (Nat.mul_le_mul p ((Nat.le_succ _).trans h.area)) h.root
  refine (show _ ≤ 40000*(e^3*(n*m*u)) from ?_).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right h.pos (by decide))))
  have a := Nat.mul_le_mul_right u z
  unfold costByLabel
  ring_nf at a ⊢
  omega

theorem leading_size (h : Fits d x C k e n m w) :
    leading d e ≤ 3*(e^7*(n^2*w)) := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left (e^3) (Nat.pow_le_pow_left h.area 2))
    h.localRoot).trans (le_of_eq ?_)
  ring

end Format

end
end FastLDMI.Blocking.Tree
