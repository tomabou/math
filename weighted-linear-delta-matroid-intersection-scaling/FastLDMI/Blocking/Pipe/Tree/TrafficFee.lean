import FastLDMI.Blocking.Pipe.Tree.PriceCubic

/-! The local-distribution and refresh envelopes each gain at most one additional logarithmic factor. -/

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

open Numeric.Mosaic

def leading (d : Curve.Sizes) (e : ℕ) :=
  e^3*(d.capacity+1)^2*d.localRank

theorem e_account (a : Numeric.Rates x C d) (h : Fits d x C k e n m w) :
    e*account x C ≤ leading d e := by
  rw [account,← a.ceiling]
  calc
    _ ≤ e * (e * ((d.capacity+1)*(d.capacity+1)*d.localRank*e)) := by
      have := h.price
      have := h.coarse
      gcongr <;> omega
    _ = _ := by unfold leading;ring

theorem search_budget (a : Numeric.Rates x C d) (h : Fits d x C k e n m w) :
    refreshPay d x C 20 2 + searchFee d x C ≤ 600000000000000 * leading d e := by
  have f := e_account a h
  have z := (Nat.le_mul_of_pos_left (account x C) h.pos).trans f
  have v := (Nat.mul_le_mul_right (account x C) h.searches).trans f
  have t := (Nat.mul_le_mul_right (account x C) h.side).trans f
  unfold refreshPay searchFee
  ring_nf at v t ⊢
  omega

theorem local_budget (a : Numeric.Rates x C d) (h : Fits d x C k e n m w) :
    1000*(d.capacity+1)^2 + foundation d.capacity k + finalRate d.capacity C +
      costByCall d.capacity*(5*d.capacity) + volumePrice C k d.capacity*(7*d.capacity) ≤
      20000000000000 * leading d e := by
  refine (local_prices h.pos ((Nat.le_succ _).trans h.height)
    ((Nat.le_add_right ..).trans h.price)).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ a.shape.localPos)

end Format

end
end FastLDMI.Blocking.Tree
