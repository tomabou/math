import FastLDMI.Arbor.Leaf

/-!
# Swapping both axes of a leaf under a physical pivot

The new leaf basis is the inverse transpose of the old one on
toggled pairs. The comparison between the lower ends is therefore
exactly the comparison at identity leaf bases.
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {L M A B : Matrix V V K} {q : V → ℤ} {h : V} {D : Finset V}

def switch (D : Finset V) (L : Matrix V V K) : Matrix V V K :=
  if D = ∅ then L else (L⁻¹)ᵀ

theorem switch_unit (u : IsUnit L.det) (D : Finset V) : IsUnit (switch D L).det := by
  rw [switch]; split
  · exact u
  · rw [det_transpose]; exact isUnit_nonsing_inv_det _ u

theorem basis_contra (u : IsUnit L.det) :
    basis (L⁻¹)ᵀ * turn K univ = turn K univ * basis L := by
  have e : ((L⁻¹)ᵀ)⁻¹ᵀ = L := by
    rw [← transpose_nonsing_inv,Matrix.nonsing_inv_nonsing_inv _ u,transpose_transpose]
  have t (x : H V → K) : turn K univ *ᵥ x = Sum.elim (mom x) (pos x) := by
    rw [turn_mv]; ext i; cases i <;> simp [Polar.changeAt,mom,pos]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec,t,t,basis_mv,basis_mv,e]
  rfl

theorem basis_switch (u : IsUnit L.det) (d : D = ∅ ∨ D = univ) :
    basis (switch D L) * turn K D = turn K D * basis L := by
  rw [switch]
  split
  · rename_i z; rw [z,turn_empty,Matrix.one_mul,Matrix.mul_one]
  rename_i z
  rw [d.resolve_left z,basis_contra u]

namespace Table

theorem pair_up (w : IsUnit L.det) (b : Alt B) (a : Alt A) (p : Respects (-q) q A)
    (j : D = ∅ ∨ D = univ) :
    Up (pair q L A) (pair (flipPrice q D) (switch D L) B) D
      (compare (slide B) (slide A) D) (Respects (-flipPrice q D) (flipPrice q D) B) := by
  have z := leaf_up b a p j
  refine ⟨⟨z.rel.inputs,z.rel.cap,?_⟩,z.approx,z.finish⟩
  change _ * (slide A * basis L) = slide B * basis (switch D L) * turn K D
  rw [← Matrix.mul_assoc,compare_eq (slide_iso a),Matrix.mul_assoc,
      ← basis_switch w j,← Matrix.mul_assoc]

end Table
end
end FastLDMI.Polar
