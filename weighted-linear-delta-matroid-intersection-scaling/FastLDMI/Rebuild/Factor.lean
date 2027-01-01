import FastLDMI.Rebuild.Quotient

/-!
# Isometries that preserve the vertical plane

Their remaining freedom, once the action on the quotient is known,
is exactly an alternating interaction.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {A B : Change V K} {L M : Matrix V V K} {q r : V → ℤ}

theorem Iso.pure (a : Iso A) (e : Projects A 1) (p : V → K) :
    A *ᵥ Sum.elim (0 : V → K) p = Sum.elim (0 : V → K) p := by
  have z (x) : pos (A *ᵥ x) = pos x := (e x).trans (one_mulVec _)
  apply pos_mom (z _)
  ext i
  have y := a.polar (Sum.elim (Star.unitVec K i) 0) (Sum.elim (0 : V → K) p)
  rw [polar_parts,polar_parts,z,z] at y
  change Star.unitVec K i ⬝ᵥ mom (A *ᵥ Sum.elim (0 : V → K) p) + (0 : V → K) ⬝ᵥ _ =
    Star.unitVec K i ⬝ᵥ p + (0 : V → K) ⬝ᵥ _ at y
  rw [zero_dotProduct,zero_dotProduct,Star.unit_dot,Star.unit_dot,add_zero,add_zero] at y
  exact y

theorem Iso.identity (a : Iso A) (e : Projects A 1) : A = slide (pBlock A) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  suffices ∀ x : H V → K, A *ᵥ x = slide (pBlock A) *ᵥ x from this _
  intro x
  apply pos_mom
  · rw [e,projects_slide _ _]
  · have y : x = Sum.elim (pos x) (0 : V → K) + Sum.elim (0 : V → K) (mom x) := by
      ext j; cases j <;> simp [pos,mom]
    conv => lhs; rw [y,mulVec_add,a.pure e]
    rw [slide_mv]
    change mom (A *ᵥ Sum.elim (pos x) 0) + mom x = pBlock A *ᵥ pos x + mom x
    rw [p_apply]

theorem Iso.alt_slide (a : Iso (slide M)) : Alt M := by
  apply Star.alt_of_quad
  intro x
  have z := a.energy (Sum.elim x 0)
  rw [slide_mv] at z
  change x ⬝ᵥ (M *ᵥ x + 0) = x ⬝ᵥ 0 at z
  rwa [add_zero,dotProduct_zero] at z

theorem Iso.factor (a : Iso A) (e : Projects A L) :
    ∃ Z : Matrix V V K, Alt Z ∧ A = slide Z * basis L := by
  have u := e.unit a
  have b := basis_iso u
  have t := a.mul b.inv
  have x := e.mul ((projects_basis L).inv b)
  rw [mul_nonsing_inv _ u] at x
  have h := t.identity x
  refine ⟨_,Iso.alt_slide (h ▸ t),?_⟩
  rw [← h,Matrix.mul_assoc,nonsing_inv_mul _ b.unit,Matrix.mul_one]

theorem Iso.filter_iff (a : Iso A) (e : Projects A L) (g : Compatible q r L)
    {Z : Matrix V V K} (w : A = slide Z * basis L) :
    Preserves q r A ↔ Respects (-q) q Z := by
  rw [← slide_filter]
  refine ⟨fun y => (Preserves.left y g.preserves w.symm).filtered,fun x => ⟨a,?_⟩⟩
  rw [w]
  exact x.mul g.preserves.filtered

theorem iso_cover (a : Iso A) (b : Iso B)
    (x : ∀ v, pos (A *ᵥ v) = pos (B *ᵥ v)) :
    ∃ Z : Matrix V V K, Alt Z ∧ A = slide Z * B := by
  have y := a.mul b.inv
  have h : Projects (A*B⁻¹) 1 := by
    intro v
    rw [← mulVec_mulVec,x,mulVec_mulVec,mul_nonsing_inv _ b.unit,one_mulVec,one_mulVec]
  have e := y.identity h
  refine ⟨_,Iso.alt_slide (e ▸ y),?_⟩
  rw [← e,Matrix.mul_assoc,nonsing_inv_mul _ b.unit,Matrix.mul_one]

end
end FastLDMI.Polar
