import Rank2.Internal.Spokes

/-! An ordinary module of the leaf table is an admissible split in
the original bordered instance. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {i j k t : Fin m}
    {W : Cells m K} {S V : Set (Fin m)}

def Identical (W : Cells m K) (i j t : Fin m) :=
  W i t = W j t ∧ W t i = W t j

def Uniform (W : Cells m K) (S V : Set (Fin m)) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ t ∈ V \ S, Identical W i j t

def Prime (W : Cells m K) (V : Set (Fin m)) :=
  ∀ S ⊆ V, Uniform W S V → S.Subsingleton ∨ S = V

def leaves (k : Fin m) : Set (Fin m) := {i | i ≠ k}

theorem Center.write (hc : Center W k) (hi : i ≠ k) (hj : j ≠ k) :
    W i j = fan W k i * table W k i j * (fan W k j).adjugate +
      src * f W k j + g W k i * snk := by
  have he := hc.spokes.body i j hi hj
  rw [tuned,block_expand] at he
  rw [← he]
  abel

private theorem forward_relation (M N T : Mat2 K) (r : Row K) (h : M 1 0 ≠ 0) :
    base N * T + src*r + column (N 0 1) (N 1 1)*snk =
    form N M (base M * T + src*r + column (M 0 1) (M 1 1)*snk) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form,base,src,column,snk,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

private theorem reverse_relation (M N D E T : Mat2 K) (r : Col K) (d e : K) (h : D 1 0 ≠ 0)
    (ha : M 1 0 = -D 1 0) (hb : N 1 0 = -E 1 0)
    (hc : M 1 1 = D 0 0 + d) (hd : N 1 1 = E 0 0 + d) :
    T * (base E).adjugate + src * line (N 0 0) (N 0 1 - e) + r * snk =
    form (T * (base D).adjugate + src * line (M 0 0) (M 0 1 - e) + r * snk)
      M N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form,base,src,line,snk,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      ha,hb,hc,hd] <;> field_simp <;> ring

theorem Center.across (hc : Center W k) (hi : i ≠ k) (hj : j ≠ k) (ht : t ≠ k)
    (he : Identical (table W k) i j t) :
    FitsCells W i k j t := by
  rw [fits_cells,hc.write hj ht,hc.write hi ht,hc.write ht hj,hc.write ht hi,
    ← he.1,← he.2]
  constructor
  · rw [Matrix.mul_assoc,Matrix.mul_assoc (fan W k i)]
    simp only [g,ite_eq_right hi,ite_eq_right hj,fan]
    exact forward_relation _ _ _ _ (hc.full _ hi)
  · simp only [f,ite_eq_right hi,ite_eq_right hj,fan]
    have h₁ := hc.up i
    have h₂ := hc.up j
    rw [defect,sub_eq_zero] at h₁ h₂
    exact reverse_relation _ _ _ _ _ _ _ _ (hc.full i hi) (hc.alt.flip i k)
      (hc.alt.flip j k) h₁ h₂

theorem Center.prime (hc : Center W k) (ha : Atomic (web W hc.alt) Set.univ) :
    Prime (table W k) (leaves k) := by
  intro S hs hu
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · left; rw [h]; exact Set.subsingleton_empty
  have he : (web W hc.alt).edge i k := hc.full i (hs hi)
  have hb : (web W hc.alt).Across i k S (Set.univ \ S) := by
    intro j hj t ht
    by_cases hk : t = k
    · subst t; exact Web.fits_col he _
    exact hc.across (hs hi) (hs hj) hk (hu _ hi _ hj _ ⟨hk,ht.2⟩)
  refine (ha _ (Set.subset_univ S) (hb.between he)).imp_right fun h => Set.Subset.antisymm hs ?_
  intro t ht
  by_contra hn
  have hk : k ∉ S := fun hh => hs hh rfl
  exact ht (h ⟨trivial,hn⟩ ⟨trivial,hk⟩)

end Rank2.Internal.Star
