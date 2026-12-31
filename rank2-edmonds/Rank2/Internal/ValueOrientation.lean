import Rank2.Internal.ValueTable
import Mathlib.GroupTheory.Perm.Fin

/-! Recovering the determinant with rows and columns in increasing order.
The two signs are explicitly products over pairs of original indices, with
the unused positions contributing one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Matrix Elim

variable {I J : Type} {r s : ℕ} {f : Fin r ↪ I} {g : Fin r ↪ J} {p : I → ℕ} {q : J → ℕ}

theorem represented {i : Fin r ↪ I} (h : ∀ a, f a ∈ Set.range i) :
    ∃ σ : Equiv.Perm (Fin r), ∀ a, i a = f (σ a) := by
  obtain ⟨e,he⟩ := restrict_emb h
  let τ := Equiv.ofBijective e (Fintype.bijective_iff_injective_and_card e |>.mpr
    ⟨e.injective,rfl⟩)
  refine ⟨τ.symm,fun a => ?_⟩
  have h₀ := he (τ.symm a)
  change i (τ (τ.symm a)) = _ at h₀
  rwa [τ.apply_symm_apply] at h₀

theorem pair_det {R : Type} [CommRing R] (A : Matrix I J R)
    (f : Fin r ↪ I) (g : Fin r ↪ J) {i : Fin r ↪ I} {j : Fin r ↪ J}
    {σ τ : Equiv.Perm (Fin r)} (hi : ∀ a, i a = f (σ a)) (hj : ∀ a, j a = g (τ a)) :
    (A.submatrix i j).det = ((σ.sign : ℤ) : R) *
      (((τ.sign : ℤ) : R) * (A.submatrix f g).det) := by
  rw [← Matrix.det_permute', ← Matrix.det_permute]
  congr 1
  ext a b
  simp [hi,hj]

variable [LinearOrder I]

def toggle (p : I → ℕ) (i j : I) : ℤˣ :=
  if i < j then
    if p i = 0 then 1 else if p j = 0 then 1 else if p i ≤ p j then 1 else -1
  else 1

def orientation [Fintype I] (p : I → ℕ) : ℤˣ := ∏ x : I × I, toggle p x.1 x.2

theorem orientation_eq [Fintype I] (hp : Marks f p) {i : Fin r ↪ I}
    (hm : StrictMono i) {σ : Equiv.Perm (Fin r)}
    (hi : ∀ a, i a = f (σ a)) : orientation p = σ.sign := by
  have hz (j : I) (hj : j ∉ Set.range i) : p j = 0 := by
    apply hp.rest
    rintro ⟨a,rfl⟩
    exact hj ⟨σ.symm a,by rw [hi,σ.apply_symm_apply]⟩
  have he (a : Fin r) : p (i a) = (σ a).val+1 := by rw [hi,hp.image]
  rw [orientation,Fintype.prod_prod_type',Equiv.Perm.sign_eq_prod_prod_Ioi]
  symm
  apply Fintype.prod_of_injective i i.injective
  · intro a ha
    apply Finset.prod_eq_one
    intro b _
    simp [toggle,hz a ha]
  · intro a
    rw [← Finset.filter_lt_eq_Ioi,Finset.prod_filter]
    apply Fintype.prod_of_injective i i.injective
    · intro b hb
      by_cases h : p (i a) = 0 <;> simp [toggle,hz b hb,h]
    · intro b
      simp only [toggle,hm.lt_iff_lt,he]
      by_cases h : a < b
      · have hn : σ a ≠ σ b := σ.injective.ne h.ne
        have hg : ((σ a).val ≤ (σ b).val) ↔ σ a < σ b := by omega
        simp [h,hg]
      · simp [h]

variable [LinearOrder J] [Fintype I] [Fintype J] {K : Type} [Field K]

theorem in_order {A : Matrix I J K} {i : Fin s ↪ I} {j : Fin s ↪ J}
    (hi : StrictMono i) (hj : StrictMono j)
    (hx : ∀ a ∉ Set.range i, ∀ b, A a b = 0) (hy : ∀ b ∉ Set.range j, ∀ a, A a b = 0)
    (hn : (A.submatrix i j).det ≠ 0)
    (hr : A.rank = r) (hd : (A.submatrix f g).det ≠ 0) (hp : Marks f p) (hq : Marks g q) :
    (A.submatrix i j).det = ((orientation p : ℤ) : K) *
      (((orientation q : ℤ) : K) * (A.submatrix f g).det) := by
  have hf : ∀ a, f a ∈ Set.range i := fun a => by
    by_contra ha
    exact hd (Matrix.det_eq_zero_of_row_eq_zero a fun b => hx _ ha _)
  have hg : ∀ b, g b ∈ Set.range j := fun b => by
    by_contra hb
    exact hd (Matrix.det_eq_zero_of_column_eq_zero b fun a => hy _ hb _)
  have hsr := (minor_le hn).trans hr.le
  have hrs : r ≤ s := by
    obtain ⟨u,_⟩ := restrict_emb hf
    simpa using Fintype.card_le_of_embedding u
  have hrs' := hrs.antisymm hsr
  subst s
  obtain ⟨σ,hσ⟩ := represented hf
  obtain ⟨τ,hτ⟩ := represented hg
  rw [orientation_eq hp hi hσ,orientation_eq hq hj hτ]
  exact pair_det A f g hσ hτ

end Rank2.Value
