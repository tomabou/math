import FastLDMI.Ports.Probe
import FastLDMI.Bundle.Transport

/-!
# The quotient by the vertical plane

Once a map carries the selected plane to the vertical one, only its
position projection is needed in the upward part of reconstruction.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {A B : Change V K} {L M : Matrix V V K}
  {q r : V → ℤ} {x : H V → K}

def zBlock (A : Change V K) := A.submatrix inl inl
def pBlock (A : Change V K) := A.submatrix inr inl

def Projects (A : Change V K) (L : Matrix V V K) :=
  ∀ x, pos (A *ᵥ x) = L *ᵥ pos x

def Vertical (A : Change V K) := ∀ x, pos x = 0 → pos (A *ᵥ x) = 0

omit [DecidableEq V] in
theorem z_apply (A : Change V K) (z : V → K) :
    pos (A *ᵥ Sum.elim z 0) = zBlock A *ᵥ z := by
  ext i; rw [pos,Function.comp_apply,mulVec,dotProduct,Fintype.sum_sum_type]
  simp [mulVec,zBlock,dotProduct]

omit [DecidableEq V] in
theorem p_apply (A : Change V K) (z : V → K) :
    mom (A *ᵥ Sum.elim z 0) = pBlock A *ᵥ z := by
  ext i; rw [mom,Function.comp_apply,mulVec,dotProduct,Fintype.sum_sum_type]
  simp [mulVec,pBlock,dotProduct]

omit [DecidableEq V] in
theorem Vertical.projects (v : Vertical A) : Projects A (zBlock A) := by
  intro x
  have y : x = Sum.elim (pos x) (0 : V → K) + Sum.elim (0 : V → K) (mom x) := by
    ext i; cases i <;> simp [pos,mom]
  have e := v (Sum.elim 0 (mom x)) rfl
  conv => lhs; rw [y,mulVec_add]
  change pos (A *ᵥ Sum.elim (pos x) 0) + pos (A *ᵥ Sum.elim 0 (mom x)) = _
  rw [e,add_zero,z_apply]

theorem projects_one : Projects (1 : Change V K) 1 := fun _ => by simp

theorem projects_slide (C : Matrix V V K) : Projects (slide C) 1 := by
  intro x; rw [slide_mv,one_mulVec]; rfl

theorem projects_basis (L : Matrix V V K) : Projects (basis L) L := by
  intro x; rw [basis_mv]; rfl

namespace Projects

omit [DecidableEq V] in
theorem vertical (h : Projects A L) : Vertical A :=
  fun x e => by rw [h x,e,mulVec_zero]

theorem unique (h : Projects A L) (u : Projects A M) : L = M := by
  apply Matrix.ext_of_mulVec_single
  intro i
  simpa only [show pos (Sum.elim (Star.unitVec K i) 0) = Star.unitVec K i from rfl] using
    (h (Sum.elim (Star.unitVec K i) 0)).symm.trans (u _)

theorem block (h : Projects A L) : zBlock A = L := h.vertical.projects.unique h

theorem unit (h : Projects A L) (a : Iso A) : IsUnit L.det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit]
  intro z
  obtain ⟨x,e⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr a.unit) (Sum.elim z 0)
  exact ⟨pos x,by rw [← h,e]; rfl⟩

omit [DecidableEq V] in
theorem mul (h : Projects A L) (k : Projects B M) : Projects (A*B) (L*M) := by
  intro x; rw [← mulVec_mulVec,h _,k _,mulVec_mulVec]

theorem inv (h : Projects A L) (a : Iso A) : Projects A⁻¹ L⁻¹ := by
  intro x
  have e := h (A⁻¹ *ᵥ x)
  rw [mulVec_mulVec,mul_nonsing_inv _ a.unit,one_mulVec] at e
  rw [e,mulVec_mulVec,nonsing_inv_mul _ (h.unit a),one_mulVec]

theorem filt (h : Projects A L) (u : Preserves q r A) : Respects q r L := by
  rw [← h.block]; intro i j n; exact @u.filtered (.inl i) (.inl j) n

theorem compatible (h : Projects A L) (u : Preserves q r A) : Compatible q r L :=
  ⟨h.unit u.toIso,h.filt u,le_antisymm (term_le (h.filt u) (h.unit u.toIso).ne_zero)
    (term_le ((h.inv u.toIso).filt u.inv) (isUnit_nonsing_inv_det _ (h.unit u.toIso)).ne_zero)⟩

theorem slide_left (h : Projects A L) (C : Matrix V V K) : Projects (slide C * A) L := by
  simpa using (projects_slide C).mul h

theorem slide_right (h : Projects A L) (C : Matrix V V K) : Projects (A * slide C) L := by
  simpa using h.mul (projects_slide C)

end Projects

theorem Iso.polar (a : Iso A) (x y : H V → K) :
    Polar.polar (A *ᵥ x) (A *ᵥ y) = Polar.polar x y := by
  rw [Polar.polar,← mulVec_add,a.energy,a.energy,a.energy]; rfl

omit [DecidableEq V] in
theorem polar_parts (x y : H V → K) :
    polar x y = pos x ⬝ᵥ mom y + pos y ⬝ᵥ mom x := by
  rw [polar,energy,energy,energy]
  change (pos x + pos y) ⬝ᵥ (mom x + mom y) - _ - _ = _
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  unfold pos mom
  ring

end
end FastLDMI.Polar
