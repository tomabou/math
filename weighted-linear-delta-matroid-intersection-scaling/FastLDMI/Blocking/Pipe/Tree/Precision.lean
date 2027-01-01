import FastLDMI.Blocking.Pipe.Tree.LastRule

/-! Absorbing the fixed seventh power of the grid loss into an arbitrary positive exponent. -/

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

def suitable (ε : ℝ) (r : ℕ) := 0 < r ∧ (7:ℝ) ≤ ε * ((12*r-1:ℕ):ℝ)

theorem fine (h : 0 < ε) : ∃ r, suitable ε r := by
  obtain ⟨r,t⟩ := exists_nat_gt (7 / ε)
  have u : (7:ℝ) < r*ε := (div_lt_iff₀ h).mp t
  have b : 0 < r := by
    by_contra! a
    rw [Nat.eq_zero_of_le_zero a] at u
    norm_num at u
  refine ⟨r,b,?_⟩
  rw [mul_comm]
  exact u.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    (show r ≤ 12*r-1 by omega)) h.le)

theorem absorb {D : ℕ} (h : 0 < i) (a : (7:ℝ) ≤ ε*i) (y : 0 < D)
    (p : 0 < n) (v : b^i ≤ D*n) :
    (b:ℝ)^7 ≤ (D:ℝ)^7 * (n:ℝ)^ε := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast p
  have t : (1:ℝ) ≤ D := by exact_mod_cast y
  have e := Real.rpow_le_rpow_of_exponent_le u a
  rw [Real.rpow_mul_natCast (by positivity),Real.rpow_ofNat] at e
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) h.ne').mp
  rw [mul_pow,← pow_mul,mul_comm (7:ℕ),pow_mul]
  have g : (b:ℝ)^i ≤ D*(n:ℝ) := by exact_mod_cast v
  refine (pow_le_pow_left₀ (by positivity) g 7).trans ?_
  rw [mul_pow]
  exact mul_le_mul (le_self_pow₀ (one_le_pow₀ t) h.ne') e (by positivity) (by positivity)

end Format

end
end FastLDMI.Blocking.Tree
