import FastLDMI.TS2.Border.Adjust

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Border

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {J : Finset V}
    {B Q : Matrix V V K} {f r z : V → K} {u : K}

theorem scale (a : u ≠ 0) (p : KernelTest B J f r) : KernelTest (u • B) J f r := by
  intro z x y t l m n
  have w : ∀ j ∈ J, (B *ᵥ z) j = ((u⁻¹*x) • f + (u⁻¹*y) • r) j := by
    intro j h
    have e := congrArg (u⁻¹ • ·) (n j h)
    simpa only [smul_mulVec,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,← mul_assoc,
      inv_mul_cancel₀ a,one_mul] using e
  obtain ⟨e,v,k⟩ := p _ _ _ t l m w
  exact ⟨e,(mul_eq_zero.mp v).resolve_left (inv_ne_zero a),
    (mul_eq_zero.mp k).resolve_left (inv_ne_zero a)⟩

theorem erase (a : u ≠ 0) : KernelTest (u • B) J f r ↔ KernelTest B J f r := by
  refine ⟨fun p => ?_,scale a⟩
  simpa only [inv_smul_smul₀ a] using scale (inv_ne_zero a) p

theorem inverse (p : KernelTest B J f r) : KernelTest (-B) J (-f) (-r) := by
  intro z x y t l m n
  exact p z x y t (by simpa using l) (by simpa using m) (fun j h => by
    have e := n j h
    rw [neg_mulVec,smul_neg,smul_neg,← neg_add] at e
    exact neg_injective e)

theorem change : KernelTest (-B) J (-f) (-r) ↔ KernelTest B J f r := by
  refine ⟨fun p => ?_,inverse⟩
  simpa only [neg_neg] using inverse p

theorem regain (a : u ≠ 0) (v : IsUnit Q.det) (b : Borderless (· ∈ J) Q) :
    KernelTest (-(u • (Q * B * Qᵀ))) J (-(Q *ᵥ f)) (-(Q *ᵥ r)) ↔
      KernelTest B J f r := by
  rw [change,erase a,congruent v b]

end Border

end
end FastLDMI.TS2
