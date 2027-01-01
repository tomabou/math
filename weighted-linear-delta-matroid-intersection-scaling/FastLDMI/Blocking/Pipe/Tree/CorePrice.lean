import FastLDMI.Blocking.Pipe.Tree.PeakPrice

/-! A single natural-number upper bound before absorbing the grid precision and the closing call. -/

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

def targetUnits (n m w u : ℕ) := n^2*w + n*m*u

def chargeLimit (e n m w u : ℕ) := 2000000000000000 * (e^7 * targetUnits n m w u)

theorem setup_bound (z : Kit) (C p G : ℕ) :
    setup z p G ≤ leading (sizes z p G) (envelope z.depth C p) := by
  have h := (envelope_data z.depth C p).2.2.2.2.2
  have a := (envelope_data z.depth C p).1
  refine (setup_fee z p G).trans ((Nat.mul_le_mul (h.trans (cube a))
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)).trans ?_)
  exact Nat.le_mul_of_pos_right _ (balanced z p G).localPos

theorem core_price (a : Numeric.Rates x C d) (h : Fits d x C k e n m w)
    (v : t ≤ d.successes) (r : s ≤ leading d e) :
    s + (1000*(d.capacity+1)^2 + executionFee d x C k L (2*t+(u+u))) ≤
      L + chargeLimit e n m w u := by
  have i := local_budget a h
  have j := search_budget a h
  have l := terminal_price a h v
  have p := pair_price (u:=u) h
  have q := leading_size h
  rw [executionFee,campaignFee,mul_add (costByLabel d C),chargeLimit,targetUnits,mul_add (e^7)]
  omega

end Format

end
end FastLDMI.Blocking.Tree
