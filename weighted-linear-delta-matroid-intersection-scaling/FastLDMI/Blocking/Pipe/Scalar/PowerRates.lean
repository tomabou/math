import FastLDMI.Blocking.Pipe.Scalar.ReservePower

/-! Convert the certified real exponents into the integer tariffs used by the rest of the scheduler. The square-root width q satisfies m ≤ q². -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

theorem double (h : 0 < m) (g : ε ≤ 3) :
    ((2*m:ℕ):ℝ)^ε ≤ 8*(m:ℝ)^ε := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) g) ?_
  norm_num

theorem pay_eliminate (h : 0 < m) (e : m ≤ q*q) (g : 0 < ε) (y : ε ≤ 1/4) :
    ((m+1:ℕ):ℝ)^(9/4+ε) ≤ 8*((m:ℝ)*m*q) := by
  refine le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show m+1 ≤ 2*m by omega)) (by linarith)) ?_
  exact (double h (by linarith : (9/4+ε:ℝ) ≤ 3)).trans
    (mul_le_mul_of_nonneg_left (pay_square h e y) (by norm_num))

theorem pay_budget (e : m ≤ q*q) (h : 0 < m) (g : ε ≤ 1/4)
    (v : (m:ℝ)^ε ≤ b) (k : ℕ) :
    MM.Bank.roof (2*m) k ε ≤ 8*b*((m:ℝ)*m+(m:ℝ)*q*k) := by
  have p : (m:ℝ)^(2+ε) ≤ m*(m:ℝ)*b := by
    rw [Real.rpow_add (by positivity),Real.rpow_two,pow_two]
    exact mul_le_mul_of_nonneg_left v (by positivity)
  have t : (m:ℝ)^(3/2+ε) ≤ m*(q:ℝ)*b := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add (by positivity),
      Real.rpow_add (by positivity) 1,Real.rpow_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pay_half e) (by positivity)) v
      (by positivity) (by positivity)
  have u := (double h (by linarith : (2+ε:ℝ) ≤ 3)).trans
    (mul_le_mul_of_nonneg_left p (by norm_num))
  have w := (double h (by linarith : (3/2+ε:ℝ) ≤ 3)).trans
    (mul_le_mul_of_nonneg_left t (by norm_num))
  refine le_trans (MM.Bank.roof_first (by omega) _ _) ?_
  refine le_trans (add_le_add u (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg k))) ?_
  exact le_of_eq (by ring)

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
