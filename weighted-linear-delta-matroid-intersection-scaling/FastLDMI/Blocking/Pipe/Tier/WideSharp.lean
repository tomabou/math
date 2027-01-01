import FastLDMI.Blocking.Pipe.Tier.WideMenu

/-! A single price certificate for square subproblems from every success.  The quarter power, as opposed to the square root, is needed in the setup of the compressed factors. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

def Sharp (θ : MM.Kernels) (N a C : ℕ) :=
  ∀ {K : Type} [Field K] [DecidableEq K] {k : ℕ}, 0 < k → k ≤ N → Sweep.Price θ K k a C

theorem quarter_le (e : k ≤ a^4) : (k:ℝ)^(1/4:ℝ) ≤ a := by
  have u : (k:ℝ) ≤ (a:ℝ)^4 := by exact_mod_cast e
  have h := Real.rpow_le_rpow (Nat.cast_nonneg k) u (by norm_num : (0:ℝ) ≤ 1/4)
  rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _),show (4:ℕ)*(1/4:ℝ) = 1 by norm_num,Real.rpow_one] at h
  exact h

theorem sharp_work (p : 0 < k) (e : k ≤ a^4) (q : (k:ℝ)^ε ≤ b) :
    (k:ℝ)^(9/4+ε) ≤ b*((k:ℝ)*k*a) := by
  rw [show (9:ℝ)/4 = 2+1/4 by norm_num,Real.rpow_add (by positivity),
    Real.rpow_add (by positivity),Real.rpow_two,pow_two,mul_comm _ ((k:ℝ)^ε)]
  exact mul_le_mul q (mul_le_mul_of_nonneg_left (quarter_le e) (by positivity))
    (by positivity) (by positivity)

open MM.Schur in
theorem sharp (h : Power.Rates θ r C) (t : 0 < b)
    (u : N ≤ b^(12*r)) (l : N ≤ a^4) (p : 0 < a) :
    Sharp θ N a (C*b) := by
  obtain ⟨σ,τ,ξ,η,v,u₀,y,z⟩ := h.bounds
  have sq : MM.Schur.Good θ.wide := v.schur.good
  intro K inst dec k g m
  have w := sharp_work g (m.trans l) (pay_scale h.grid (m.trans u))
  refine ⟨g,p,Nat.mul_pos h.price t,sq,?_,?_⟩
  · have j := v.wide.work_bound K g (le_refl k) (le_refl k) (le_refl k)
    have z₁ := j.trans (mul_le_mul u₀ w (by positivity) (by positivity))
    rw [←mul_assoc] at z₁
    exact_mod_cast z₁
  intro A
  obtain ⟨o,f,e,_,s⟩ := eliminate_total sq A
  unfold eliminateTask at e
  rw [e];simp only
  refine s.trans ?_
  have j := v.schur.bound K k k
  rw [max_self] at j
  have f := rho_small h.grid
  have q := rho_pos h.grid
  have l := (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr
    (show k+1 ≤ 2*k by omega)) (show (0:ℝ) ≤ 9/4+rho r by linarith)).trans
    ((double g (show 9/4+rho r ≤ 3 by linarith)).trans
      (mul_le_mul_of_nonneg_left w (by norm_num)))
  have z₁ := j.trans (mul_le_mul_of_nonneg_left l v.schur.pos.le)
  rw [←mul_assoc] at z₁
  have z₂ := z₁.trans (mul_le_mul_of_nonneg_right y (by positivity))
  rw [←mul_assoc] at z₂
  exact_mod_cast z₂

end Wide

end
end FastLDMI.Blocking.Tree.Tier
