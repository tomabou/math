import FastLDMI.Blocking.Pipe.Tree.Precision

/-! One uniform constant for the full deterministic family over all fields, axis types and padded input sizes. -/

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

def constant (r C L : ℕ) : ℝ :=
  ((L+2000000000000000 : ℕ):ℝ) * (factor r C : ℝ)^7 * (amplify r:ℝ)^7

theorem positive_constant (r C L : ℕ) : 0 < constant r C L := by
  unfold constant factor amplify
  positivity

theorem coefficient (h : suitable ε r) (u : p+1 ≤ n) :
    (L+2000000000000000)*envelope r C p ^ 7 ≤ fee (constant r C L) ε n := by
  have y : 0 < amplify r := by unfold amplify;positivity
  have e := absorb (b:=scale r p) (by have := h.1;omega : 0 < 12*r-1) h.2 y
    ((Nat.succ_pos _).trans_le u) ((scale_power h.1 p).trans (Nat.mul_le_mul_left _ u))
  have v := mul_le_mul_of_nonneg_left e
    (show 0 ≤ ((L+2000000000000000 : ℕ):ℝ)*(factor r C:ℝ)^7 by positivity)
  rw [← mul_assoc] at v
  have q := v.trans (Nat.le_ceil _)
  rw [envelope,mul_pow,←mul_assoc]
  unfold fee constant
  exact_mod_cast q

theorem total (h : suitable ε z.depth) (a : HasRates z C) (v : 0 < G)
    (u : p+1 ≤ n) (r : n ≤ m^2) (l : G ≤ w^2)
    (b : t ≤ (sizes z p G).successes) :
    let d := sizes z p G
    let e := envelope z.depth C p
    setup z p G + (1000*(d.capacity+1)^2 +
      executionFee d (schedule z p G) (C*scale z.depth p) (depth z p) (endFee L e n w)
        (2*t+(i+i))) ≤
      budget (fee (constant z.depth C L) ε n) n m w i := by
  have f := fits a u r v l
  have x := core_price (L:=endFee L (envelope z.depth C p) n w)
    (u:=i) (operational a p v).rates f b (setup_bound z C p G)
  exact x.trans ((end_control f.pos).trans (Nat.mul_le_mul_right _ (coefficient h u)))

end Format

end
end FastLDMI.Blocking.Tree
