import NR53.Oblique

/-! The two pivot sets have equal size in every characteristic.
The matching in this proof is used only for counting and cancellation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.CrossInverse
open Matrix Finset
open scoped Classical
variable {F : Type} [Field F] {m : ℕ} {E B : Matrix (Fin m) (Fin m) F}
  {i j : Fin m}

def used (B : Matrix (Fin m) (Fin m) F) : Selection m :=
  univ.filter (fun i => ∃ j, B i j ≠ 0)

theorem mem : i ∈ used B ↔ ∃ j, B i j ≠ 0 := by simp [used]

theorem diag (b : CrossInverse E B) : i ∈ used B ↔ (B*E) i i ≠ 0 := by
  constructor
  · intro hi
    obtain ⟨j,nz⟩ := mem.mp hi
    rw [b.exactCol _ _ nz]
    simp
  · intro hi
    rw [Matrix.mul_apply] at hi
    obtain ⟨j,_,nz⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact mem.mpr ⟨j,(mul_ne_zero_iff.mp nz).1⟩

def inner (E B : Matrix (Fin m) (Fin m) F) : Matrix ↥(used Bᵀ) ↥(used B) F :=
  E.submatrix Subtype.val Subtype.val

def outer (B : Matrix (Fin m) (Fin m) F) : Matrix ↥(used B) ↥(used Bᵀ) F :=
  B.submatrix Subtype.val Subtype.val

theorem left (b : CrossInverse E B) : outer B * inner E B = 1 := by
  ext x y
  obtain ⟨z,hz⟩ := mem.mp y.property
  have t := b.exactCol _ _ hz x.val
  simp only [Matrix.mul_apply,Matrix.one_apply,← Subtype.ext_iff] at t
  rw [Matrix.mul_apply,Matrix.one_apply,← t]
  let f := fun j => B x.val j * E j y.val
  change ∑ j : ↥(used Bᵀ), f j.val = ∑ j, f j
  rw [← Finset.sum_subtype (used Bᵀ) (fun _ => Iff.rfl) f]
  apply sum_subset (subset_univ _)
  intro j _ no
  have e : B x.val j = 0 := by
    by_contra nz
    exact no (mem.mpr ⟨x.val,nz⟩)
  simp [f,e]

theorem le (b : CrossInverse E B) : (used B).card ≤ (used Bᵀ).card := by
  have a := (rank_mul_le_right (outer B) (inner E B)).trans (inner E B).rank_le_card_height
  simpa [b.left] using a

theorem size (b : CrossInverse E B) : (used B).card = (used Bᵀ).card :=
  b.le.antisymm (by simpa using b.transpose.le)

theorem matching (b : CrossInverse E B) :
    ∃ f : ↥(used B) ≃ ↥(used Bᵀ), ∀ i, E (f i).val i.val ≠ 0 := by
  let e : ↥(used B) ≃ ↥(used Bᵀ) :=
    Fintype.equivOfCardEq (by simpa using b.size)
  let S := (inner E B).submatrix e id
  have eq : (outer B).submatrix id e * S = 1 := by
    unfold S
    rw [Matrix.submatrix_mul_equiv,b.left]
    rfl
  have ne : S.det ≠ 0 := by
    intro z
    have h := congrArg Matrix.det eq
    rw [det_mul,z,mul_zero,det_one] at h
    exact zero_ne_one h
  rw [det_apply'] at ne
  obtain ⟨f,_,u⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact ⟨f.trans e,fun i => prod_ne_zero_iff.mp (mul_ne_zero_iff.mp u).2 i (mem_univ _)⟩

end NR53.CrossInverse
