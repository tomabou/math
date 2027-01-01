import FastLDMI.Blocking.Pipe.Tree.CorePrice

/-! A rectangular-block closing call at the precision of the chosen kernel family costs at most a cubic factor of the grid envelope. -/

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

def endFee (L e n w : ℕ) := L*(e^3*(n^2*w))

theorem last_height (z : Kit) (p G : ℕ) :
    (((sizes z p G).capacity+1 : ℕ) : ℝ) ^ rho z.depth ≤ 2*(scale z.depth p : ℝ) := by
  have v : 2 ≤ 2^(12*z.depth) :=
    Nat.le_self_pow (by have := z.pos;omega) _
  have t : (sizes z p G).capacity+1 ≤ (2*scale z.depth p)^(12*z.depth) := by
    have y := Nat.mul_le_mul_right ((scale z.depth p)^(12*z.depth)) v
    have h := pow_pos (scale_pos z.depth p) (12*z.depth)
    rw [capacity,mul_pow]
    omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using pay_scale z.pos t

theorem terminal_root (g : G ≤ w^2) (h : 0 < w) :
    ((G+1:ℕ):ℝ)^(1/2:ℝ) ≤ 2*w := by
  rw [←Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have a : 1 ≤ w^2 := Nat.one_le_pow _ _ h
  have y : G+1 ≤ (2*w)^2 := by rw [mul_pow];omega
  exact_mod_cast y

theorem last_bound (h : MM.Realizes θ ε σ τ ξ η)
    (v : ((N+1:ℕ):ℝ)^ε ≤ 2*(e:ℝ)) (c : N+1 ≤ e*n)
    (u : G ≤ w^2) (j : 0 < w) (q : 4*Finish.rate ξ η ε ≤ L) :
    Finish.bound ξ η ε N G ≤ (endFee L e n w : ℝ) := by
  have y := Finish.rate_pos h
  have t : ((N+1:ℕ):ℝ) ≤ (e:ℝ)*n := by exact_mod_cast c
  have z := terminal_root u j
  rw [Finish.bound,Real.rpow_add (by positivity)]
  norm_num only [Real.rpow_ofNat]
  calc
    _ ≤ Finish.rate ξ η ε * (((e:ℝ)*n)^2*(2*e)) * (2*w) := by gcongr
    _ = 4*Finish.rate ξ η ε * ((e:ℝ)^3*(n^2*(w:ℝ))) := by ring
    _ ≤ L * ((e:ℝ)^3*(n^2*(w:ℝ))) := mul_le_mul_of_nonneg_right q (by positivity)
    _ = _ := by simp [endFee]

end Format

end
end FastLDMI.Blocking.Tree
