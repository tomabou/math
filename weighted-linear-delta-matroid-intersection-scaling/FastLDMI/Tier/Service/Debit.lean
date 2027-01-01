import FastLDMI.Tier.Service.Cost

/-! # Paying for reserved history widths and square areas -/

open Finset
namespace FastLDMI.Tier.Service
open Numeric Numeric.Dispatch Numeric.Dynamic Scaling
noncomputable section

variable {m k H M N u s a b j d l h e c f g y W D R : ℕ}
    {policy : Traverse.Policy} {mode : Adapt.Mode} {tax : Tariff}
    {B C ε : ℝ}

variable (x : Currency B C ε N c) (z : Fits N m M H u s h mode)
include x z

def stowed (c N M a b : ℕ) := 100000*c*(2*N*M*a+b)
def fee (c N M : ℕ) := 1200000*c*N*M

variable {p q p' q' : ℕ}

omit x z in
@[simp] theorem stowed_zero (c N M : ℕ) : stowed c N M 0 0 = 0 := by simp [stowed]

omit x in
theorem settle (h₁ : p ≤ a) (h₂ : q ≤ b) (l : p' ≤ p+2*M) (r : q' ≤ q+m^2)
    (b₀ : y ≤ 100000 * units c N M h (4*M + 2*f + 2*(a-p)) (b-q)) :
    y + stowed c N M p' q' ≤ stowed c N M a b + fee c N M * (M*h+f) := by
  have i := Nat.pow_le_pow_left ((Nat.le_succ m).trans (smaller z (k:=m) le_rfl).1) 2
  have j := z.cover
  have v : N^2 ≤ N*M^2 := by
    rw [pow_two N]
    exact Nat.mul_le_mul_left _ j
  have d₀ : N*M^2 ≤ N*M^2*h := Nat.le_mul_of_pos_right _ z.time
  have t : N^2*h ≤ N*M^2*h := Nat.mul_le_mul_right _ v
  calc
    _ ≤ 100000 * units c N M h (4*M + 2*f + 2*(a-p)) (b-q) +
        stowed c N M (p+2*M) (q+m^2) := by unfold stowed; gcongr
    _ = 100000*c*(N^2*h+8*N*M^2+2*N*M*f+m^2+(2*N*M*a+b)) := by
      conv_rhs =>
        rw [show 2*N*M*a+b = 2*N*M*((a-p)+p)+((b-q)+q) by
          rw [Nat.sub_add_cancel h₁,Nat.sub_add_cancel h₂]]
      unfold stowed units
      ring
    _ ≤ 100000*c*(N*M^2*h+8*(N*M^2*h)+2*N*M*f+N*M^2*h+(2*N*M*a+b)) := by
      rw [Nat.mul_assoc 8 N]
      have j := i.trans (v.trans d₀)
      gcongr
    _ ≤ _ := by unfold stowed fee; ring_nf; omega

theorem Charge.paid (v : Charge policy m a b p q k j d f)
    (t : Payment tax c N M) (r : policy.threshold ≤ M)
    (l : p' ≤ p+2*policy.threshold) (w : q' ≤ q+m^2)
    (o : y ≤ amount B C ε tax N m k H M u s (a-p) (b-q) j d mode) :
    y + stowed c N M p' q' ≤ stowed c N M a b + fee c N M * (M*h+f) := by
  refine settle z v.col v.area (by omega) w (o.trans (total x z v.steps t ?_ ?_ _))
  · have := v.pick; have := z.pos; omega
  have := v.pick; have := v.edges; have := z.pos; omega


end
end FastLDMI.Tier.Service
