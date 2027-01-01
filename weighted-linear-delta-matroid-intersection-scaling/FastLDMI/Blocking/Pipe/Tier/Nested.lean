import FastLDMI.Blocking.Pipe.Tier.Execution

/-! The same scalar program supports elimination on the half-size exponent. -/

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
namespace Epoch
namespace Schedule
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {π : Plan} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

open MM.Schur in
theorem nested (h : Power.Rates θ r C) (p : 0 < b) (w : N = b^(6*r))
    (e : q*q = N) : Permit θ N q (C*b) := by
  obtain ⟨σ,τ,ξ,η,v,u,y,z⟩ := h.bounds
  have l := rho_small h.grid
  have c : (C:ℝ) ≤ ((C*b:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right C p
  have a : MM.Schur.Good θ.wide := v.schur.good
  refine ⟨w.symm ▸ pow_pos p _,e,Nat.mul_pos h.price p,a,v.menu.good,?_,?_,?_⟩
  · intro K inst m g t
    have j := v.wide.work_bound K g (le_refl m) (le_refl m) (le_refl m)
    have y := j.trans (mul_le_mul (u.trans c) (pay_square g (t.trans e.ge) l)
      (by positivity) (by positivity))
    exact_mod_cast y
  · intro K inst dec m g t A
    obtain ⟨o,k,f,_,s⟩ := eliminate_total a A
    unfold eliminateTask at f
    rw [f];simp only
    refine s.trans ?_
    have j := v.schur.bound K m m
    rw [max_self] at j
    have z₁ := j.trans (mul_le_mul_of_nonneg_left
      (pay_eliminate g (t.trans e.ge) v.positive l) v.schur.pos.le)
    rw [←mul_assoc] at z₁
    have z₂ := z₁.trans (mul_le_mul_of_nonneg_right (y.trans c) (by positivity))
    exact_mod_cast z₂
  intro K inst m k g t a
  have y := v.menu.bound K (by omega : 0 < 2*m) (by omega : m ≤ 2*m)
    (by omega : m ≤ 2*m) a
  have z₁ := y.trans (mul_le_mul_of_nonneg_left
    (pay_budget (t.trans e.ge) g l (pay_scale h.grid (t.trans (w.le.trans (Nat.pow_le_pow_right p (by omega))))) k) v.menu.pos.le)
  rw [←mul_assoc,←mul_assoc] at z₁
  have z₂ := z₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg b)) (by positivity))
  exact_mod_cast z₂


end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
