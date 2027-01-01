import FastLDMI.Ports.Slide

/-!
# Change of basis on positions and the contragredient on momenta
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {L M B : Matrix V V K} {q s t : V → ℤ}

def basis (L : Matrix V V K) : Change V K := fromBlocks L 0 0 (L⁻¹)ᵀ

theorem basis_mv (L : Matrix V V K) (x : H V → K) :
    basis L *ᵥ x = Sum.elim (L *ᵥ pos x) ((L⁻¹)ᵀ *ᵥ mom x) := by
  simp [basis,fromBlocks_mulVec,pos,mom]

theorem basis_mul (L M : Matrix V V K) : basis L * basis M = basis (L*M) := by
  simp [basis,fromBlocks_multiply,Matrix.mul_inv_rev]

@[simp] theorem basis_one : basis (1 : Matrix V V K) = 1 := by simp [basis]

theorem basis_inv (u : IsUnit L.det) : (basis L)⁻¹ = basis L⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [basis_mul,mul_nonsing_inv _ u,basis_one]

theorem basis_iso (u : IsUnit L.det) : Iso (basis L) := by
  constructor
  · apply IsUnit.of_mul_eq_one _ (b := (basis L⁻¹).det)
    rw [← det_mul,basis_mul,mul_nonsing_inv _ u,basis_one,det_one]
  · intro x
    rw [basis_mv]
    change L *ᵥ pos x ⬝ᵥ (L⁻¹)ᵀ *ᵥ mom x = _
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,
      nonsing_inv_mul _ u,one_mulVec]; rfl

theorem slide_basis (u : IsUnit L.det) (B : Matrix V V K) :
    slide B * basis L = basis L * slide (Lᵀ * B * L) := by
  have w : (L⁻¹)ᵀ * Lᵀ = 1 := by rw [← transpose_mul,mul_nonsing_inv _ u,transpose_one]
  simp only [slide,basis,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    zero_add,Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc,w]

theorem basis_slide (u : IsUnit L.det) (B : Matrix V V K) :
    basis L * slide B = slide ((L⁻¹)ᵀ * B * L⁻¹) * basis L := by
  have w : Lᵀ * (L⁻¹)ᵀ = 1 := by rw [← transpose_mul,nonsing_inv_mul _ u,transpose_one]
  rw [slide_basis u,← Matrix.mul_assoc,← Matrix.mul_assoc,w,Matrix.one_mul,Matrix.mul_assoc,
    nonsing_inv_mul _ u,Matrix.mul_one]

theorem basis_count (u : IsUnit L.det) :
    Preserves (fun _ => 1) (fun _ => 1) (basis L) := by
  refine ⟨basis_iso u,?_⟩
  rintro (i|i) (j|j) n
  · exact le_rfl
  · exact (n rfl).elim
  · exact (n rfl).elim
  · exact le_rfl

structure Compatible (q s : V → ℤ) (L : Matrix V V K) : Prop where
  unit : IsUnit L.det
  filt : Respects q s L
  sum : ∑ i, q i = ∑ i, s i

namespace Compatible
variable (h : Compatible q s L)
include h

theorem inv : Compatible s q L⁻¹ :=
  ⟨isUnit_nonsing_inv_det L h.unit,h.filt.inv h.sum,h.sum.symm⟩

theorem mul (g : Compatible s t M) : Compatible q t (L*M) :=
  ⟨by rw [det_mul]; exact h.unit.mul g.unit,h.filt.mul g.filt,h.sum.trans g.sum⟩

theorem preserves : Preserves q s (basis L) := by
  refine ⟨basis_iso h.unit,?_⟩
  rintro (i|i) (j|j) n
  · exact h.filt n
  · exact (n rfl).elim
  · exact (n rfl).elim
  · exact h.inv.filt.transpose n

theorem leading : Compatible q s (lead q s L) :=
  ⟨by rw [h.filt.det_lead h.sum]; exact h.unit,Respects.eq_part ..,h.sum⟩

theorem lead_basis : lead (price q) (price s) (basis L) = basis (lead q s L) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · simp [basis,lead_apply]
  · simp [basis,lead_apply]
  · change lead (-q) (-s) (L⁻¹)ᵀ i j = ((lead q s L)⁻¹)ᵀ i j
    rw [lead_transpose,h.filt.lead_inv h.sum h.unit]

end Compatible
end
end FastLDMI.Polar
