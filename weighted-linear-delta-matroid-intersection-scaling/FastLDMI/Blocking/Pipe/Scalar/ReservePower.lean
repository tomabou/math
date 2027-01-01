import FastLDMI.Blocking.Pipe.Scalar.CheckMain

/-! A natural-number price interface for pending updates. A single constant covers square panels, principal elimination and flushes; the small rounding loss is isolated in that constant. -/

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

def rho (r : ℕ) := ((12*r : ℕ):ℝ)⁻¹

theorem rho_pos (h : 0 < r) : 0 < rho r := by
  unfold rho
  positivity

theorem rho_small (h : 0 < r) : rho r ≤ 1/4 := by
  have y : (4:ℝ) ≤ ((12*r:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ 12*r by omega)
  rw [rho,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) y

theorem pay_scale (h : 0 < r) (e : m ≤ b^(12*r)) :
    (m:ℝ)^rho r ≤ b := by
  refine le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr e) (rho_pos h).le) ?_
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg _),rho,
    mul_inv_cancel₀ (by positivity),Real.rpow_one]

theorem pay_half (e : m ≤ q*q) : (m:ℝ)^(1/2:ℝ) ≤ q := by
  rw [←Real.sqrt_eq_rpow]
  refine le_trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr e)) ?_
  rw [Nat.cast_mul,←pow_two,Real.sqrt_sq (Nat.cast_nonneg _)]

theorem pay_square (h : 0 < m) (e : m ≤ q*q) (y : ε ≤ 1/4) :
    (m:ℝ)^(9/4+ε) ≤ (m:ℝ)*m*q := by
  have l : (1:ℝ) ≤ m := by exact_mod_cast h
  refine le_trans (Real.rpow_le_rpow_of_exponent_le l
    (show 9/4+ε ≤ 2+1/2 by linarith)) ?_
  rw [Real.rpow_add (by positivity),Real.rpow_two,pow_two]
  exact mul_le_mul_of_nonneg_left (pay_half e) (by positivity)

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
