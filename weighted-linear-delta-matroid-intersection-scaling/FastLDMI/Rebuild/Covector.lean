import FastLDMI.Rebuild.Kernel

/-!
# Reading the new covector from the physical solution

The position basis chosen for the children acts contragrediently on
the new covector. The result agrees up to scale with the distinguished
row of the quotient comparison. No normalization of the kernel vector
is required.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A L M : Matrix V V K} {D J : Finset V} {h i k : V}
  {f z : V → K} {a c : K} {P : Rep V K} {x v : H V → K}
  {U T R : Change V K} {q r s : V → ℤ} {l : ℤ}

theorem Projects.dual (u : Iso T) (t : Projects T M) (p : pos v = 0) :
    mom (T *ᵥ v) = (M⁻¹)ᵀ *ᵥ mom v := by
  obtain ⟨Z,_,e⟩ := u.factor t
  rw [e,← mulVec_mulVec,slide_mv,basis_mv,p,mulVec_zero]
  change Z *ᵥ (0 : V → K) + (M⁻¹)ᵀ *ᵥ mom v = _
  rw [mulVec_zero,zero_add]

omit [DecidableEq V] in
theorem polar_smul (c : K) (x y : H V → K) : polar (c • x) y = c • polar x y := by
  rw [polar_parts,polar_parts]
  change (c • pos x) ⬝ᵥ mom y + pos y ⬝ᵥ (c • mom x) = _
  rw [smul_dotProduct,dotProduct_smul,smul_add]

omit [DecidableEq V] in
theorem polar_read (x : H V → K) (z : V → K) :
    polar x (Sum.elim z 0) = mom x ⬝ᵥ z := by
  rw [polar_parts]
  change pos x ⬝ᵥ 0 + z ⬝ᵥ mom x = _
  rw [dotProduct_zero,zero_add,dotProduct_comm]

theorem quotient_row (p : Plane P) (w : Shows P J) (d : Single h J i) (u : Iso R)
    (e : v = c • primitive P h J i) :
    mom (R *ᵥ v) = c • zBlock (straight P J * R⁻¹) i := by
  have y (z : V → K) :
      mom (R *ᵥ v) ⬝ᵥ z = (c • zBlock (straight P J * R⁻¹) i) ⬝ᵥ z := by
    rw [← polar_read,← u.inv.polar,mulVec_mulVec,nonsing_inv_mul _ u.unit,
      one_mulVec,e,polar_smul,primitive,← straight_row d w p,smul_dotProduct,mulVec_mulVec,
      z_apply]; rfl
  exact funext fun j => by simpa using y (Star.unitVec K j)

def covector (M : Matrix V V K) (D : Finset V) (x : H V → K) :=
  (M⁻¹)ᵀ *ᵥ mom (turn K D *ᵥ x)

theorem covector_eq (t : BranchChart A L D J h i) (u : Iso R)
    (v : Iso T) (p : Projects T M) (e : R * screen L A = T * turn K D)
    (b : Border A D (L h) z a) (n : z ≠ 0 ∨ a ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ covector M D (physicalVec A (L h) z a) =
      c • zBlock (straight (screen L A * graph D 0) J * R⁻¹) i := by
  obtain ⟨c,nc,w⟩ := t.nonzero_scale b n
  have j := quotient_row t.plane t.showAt t.single u w
  rw [mulVec_mulVec,e,← mulVec_mulVec] at j
  have x := b.on.map (turn K D)
  have a := turn_coord K D D
  rw [show D ∆ D = ∅ by simp] at a
  rw [p.dual v ((vertical_iff _).mp ((a.on_iff _).mpr x))] at j
  exact ⟨c,nc,j⟩

theorem rebuild_hub (t : BranchChart A L D J h i)
    (g : Along s i r h l (straight (screen L A * graph D 0) J)) (w : 0 ≤ l)
    (m : ModSlide q r R) (v : Iso T) (p : Projects T M)
    (e : R * screen L A = T * turn K D)
    (b : Border A D (L h) z a) (n : z ≠ 0 ∨ a ≠ 0)
    (x : Pivots q (covector M D (physicalVec A (L h) z a)) k) :
    ModAlong q k r h l
      (basis (fan k (divided k (covector M D (physicalVec A (L h) z a)))) * R) := by
  obtain ⟨c,nc,y⟩ := covector_eq t m.iso v p e b n
  rw [y,Pivots.scale nc] at x
  rw [y,divided_scale nc]
  apply ModSlide.hub g w (straight_graph t.showAt t.plane) m _ x
  unfold Sends
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc]
  have a := turn_coord K D D
  rw [show D ∆ D = ∅ by simp] at a
  have d : Sends (1 : Change V K) (turn K D * graph D 0) := by
    unfold Sends; rw [Matrix.one_mul]; exact a.symm
  have f := d.congr p v
  rw [Matrix.mul_one] at f
  exact f

end
end FastLDMI.Polar
