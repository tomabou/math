import FastLDMI.Blocking.Pipe.Tree.Roots

/-! Natural comparison bounds for the selected program, applicable under any external padding. -/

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

theorem height_extra (z : Kit) (p G : ℕ) :
    (sizes z p G).capacity + 2 ≤ 2^(depth z p) := by
  have h : scale z.depth p ≤ 2^(scale z.depth p) := Nat.lt_two_pow_self.le
  have v := Nat.pow_le_pow_left h (12*z.depth)
  rw [←pow_mul,mul_comm _ (12*z.depth)] at v
  rw [capacity,depth,pow_add]
  have w : 0 < 2^(12*z.depth*scale z.depth p) := by positivity
  norm_num
  omega

theorem fits (a : HasRates z C) (u : p+1 ≤ n) (v : n ≤ m^2)
    (g : 0 < G) (t : G ≤ w^2) :
    Fits (sizes z p G) (schedule z p G) (C*scale z.depth p) (depth z p)
      (envelope z.depth C p) n m w := by
  obtain ⟨e,i,j,l,_⟩ := envelope_data z.depth C p
  have h := area_bound z C u G
  have b := balanced z p G
  have x := (hits a p g).2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left i 4))
  obtain ⟨x₀,y₀⟩ := ranks (exactRanks z p G) h x v t
  have y : depth z p + 2 ≤ envelope z.depth C p := by unfold depth;omega
  obtain ⟨t₀,t₁⟩ := logarithms b (height_extra z p G) y
  refine ⟨e,by omega,?_,?_,h,x₀,y₀,j,by rw [base];exact i,y,t₀,t₁⟩
  · by_contra! c
    have := Nat.eq_zero_of_le_zero c
    simp [this] at v
    omega
  by_contra! c
  have := Nat.eq_zero_of_le_zero c
  simp [this] at t
  omega

end Format

end
end FastLDMI.Blocking.Tree
