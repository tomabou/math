import FastLDMI.Polar.Leading

/-!
# Isometries of the hyperbolic quadratic form

The equal-weight part of a filtered isometry preserves the same
quadratic form. We use a nonsymmetric coefficient matrix for that form
to keep the proof valid in characteristic two.
-/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B : Change V K} {q r : V → ℤ} {P : Rep V K}

def E (V K : Type) [DecidableEq V] [Field K] : Change V K :=
  Matrix.fromBlocks 0 1 0 0

theorem E_value (x : H V → K) : x ⬝ᵥ E V K *ᵥ x = energy x := by
  rw [dotProduct,Fintype.sum_sum_type]
  have l (i : V) : (E V K *ᵥ x) (inl i) = x (inr i) := by
    rw [mulVec,dotProduct,Fintype.sum_sum_type]
    simp [E,one_apply,ite_mul]
  have r (i : V) : (E V K *ᵥ x) (inr i) = 0 := by
    rw [mulVec,dotProduct,Fintype.sum_sum_type]; simp [E]
  simp only [l,r,mul_zero,sum_const_zero,add_zero]
  rfl

omit [Fintype V] in
theorem lead_E (q : V → ℤ) :
    lead (-price q) (price q) (E V K) = E V K := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [lead_apply,E,one_apply,price]
  grind

omit [Fintype V] in
theorem E_respects (q : V → ℤ) : Respects (-price q) (price q) (E V K) := by
  nth_rw 1 [← lead_E q]
  exact Respects.eq_part .. 

theorem price_sum (q : V → ℤ) : ∑ i, price q i = 0 := by
  rw [Fintype.sum_sum_type]
  simp [price,sum_neg_distrib]

structure Iso (A : Change V K) : Prop where
  unit : IsUnit A.det
  energy : ∀ x, Polar.energy (A *ᵥ x) = Polar.energy x

theorem energy_iff (A : Change V K) :
    (∀ x, energy (A *ᵥ x) = energy x) ↔ Alt (Aᵀ * E V K * A - E V K) := by
  have e (x : H V → K) :
      x ⬝ᵥ (Aᵀ * E V K * A - E V K) *ᵥ x = energy (A *ᵥ x) - energy x := by
    rw [sub_mulVec,dotProduct_sub,← mulVec_mulVec,← mulVec_mulVec,
      dotProduct_mulVec,← mulVec_transpose,transpose_transpose,E_value,E_value]
  refine ⟨fun h => Star.alt_of_quad fun x => by rw [e,h,sub_self],fun h x => ?_⟩
  rw [← sub_eq_zero,← e,Star.alternating h]

namespace Iso

theorem one : Iso (1 : Change V K) := ⟨by simp,fun _ => by simp⟩

theorem mul (h : Iso A) (k : Iso B) : Iso (A * B) := by
  refine ⟨by rw [det_mul]; exact h.unit.mul k.unit,fun x => ?_⟩
  rw [← mulVec_mulVec,h.energy,k.energy]

theorem inv (h : Iso A) : Iso A⁻¹ := by
  refine ⟨isUnit_nonsing_inv_det _ h.unit,fun x => ?_⟩
  rw [← h.energy (A⁻¹ *ᵥ x),mulVec_mulVec,mul_nonsing_inv _ h.unit,one_mulVec]

theorem map (h : Iso A) (p : Plane P) : Plane (A*P) := by
  refine ⟨?_,fun x => by rw [← mulVec_mulVec,h.energy,p.flat]⟩
  intro x y e
  rw [← mulVec_mulVec,← mulVec_mulVec] at e
  exact p.inj (mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr h.unit) e)

end Iso

theorem Iso.leading (h : Iso A) (g : Respects (price q) (price r) A) :
    Iso (lead (price q) (price r) A) := by
  constructor
  · rw [g.det_lead (by rw [price_sum,price_sum])]
    exact h.unit
  rw [energy_iff]
  have a := tight_alt ((energy_iff _).mp h.energy) (price r)
  rw [tight,sub_eq_add_neg,lead_add,lead_neg,lead_E,
      (g.transpose.mul (E_respects q)).lead_mul g,
      g.transpose.lead_mul (E_respects q),lead_transpose,lead_E,← sub_eq_add_neg] at a
  exact a

end
end FastLDMI.Polar
