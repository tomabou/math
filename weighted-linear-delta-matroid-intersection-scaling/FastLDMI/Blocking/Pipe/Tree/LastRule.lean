import FastLDMI.Blocking.Pipe.Tree.ClosingFee

/-! Obtaining the terminal-only program bound with the same kernels as the physical and diagonal updates. -/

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

structure Kit.Valid (z : Kit) (C L : ℕ) : Prop where
  rates : HasRates z C
  finish : ∃ σ τ ξ η, MM.Realizes z.kernels (rho z.depth) σ τ ξ η ∧
    4*Finish.rate ξ η (rho z.depth) ≤ L

theorem valid_exists (h : 0 < r) : ∃ (z : Kit) (C L : ℕ), z.depth = r ∧ z.Valid C L := by
  obtain ⟨z,C,u,a⟩ := kit_exists h
  obtain ⟨σ,τ,ξ,η,v,_⟩ := a.core.bounds
  exact ⟨z,C,_,u,a,_,_,_,_,v,Nat.le_ceil _⟩

theorem Kit.Valid.last (a : z.Valid C L) (u : p+1 ≤ n) (v : n ≤ m^2)
    (g : 0 < G) (t : G ≤ w^2) :
    LastRule (actual (sizes z p G)) z.kernels K (min G (p+1))
      (endFee L (envelope z.depth C p) n w) := by
  intro A h S j y
  obtain ⟨σ,τ,ξ,η,r,b⟩ := a.finish
  obtain ⟨d,q⟩ := Finish.solve_ok r (actual (sizes z p G)) h S j
  rw [(actual (sizes z p G)).length_eq,Fintype.card_fin] at q
  have f := fits a.rates u v g t
  have e : (scale z.depth p:ℝ) ≤ envelope z.depth C p := by
    exact_mod_cast (envelope_data z.depth C p).2.1
  have l := (last_height z p G).trans (mul_le_mul_of_nonneg_left e (by norm_num))
  have z' := q.trans (last_bound r l f.area (y.trans ((min_le_left ..).trans t)) f.bound b)
  exact ⟨d,by exact_mod_cast z'⟩

theorem end_control (h : 0 < e) :
    endFee L e n w + chargeLimit e n m w u ≤
      (L+2000000000000000)*e^7*targetUnits n m w u := by
  have v := Nat.mul_le_mul_left L (Nat.mul_le_mul
    (Nat.pow_le_pow_right h (by decide : 3 ≤ 7))
    (show n^2*w ≤ targetUnits n m w u from Nat.le_add_right ..))
  unfold endFee chargeLimit
  rw [add_mul,add_mul,mul_assoc L,mul_assoc 2000000000000000]
  exact Nat.add_le_add_right v _

end Format

end
end FastLDMI.Blocking.Tree
