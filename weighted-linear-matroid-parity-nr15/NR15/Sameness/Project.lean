import NR15.Sameness.Rotate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}

theorem part_entry (u : IsUnit G) (g₀ : Internal root G)
    (i j : Dir (Fin n)) (m : Radius.slot (adj (changed (ren u))) i j ≠ 0) :
    root i.1 = root j.1 := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp only [Radius.slot,Radius.coef,Radius.letter,adj_change,Bool.false_eq_true,ite_false,ite_true,
      map_zero,Pi.zero_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearMap.zero_apply,ne_eq,not_true_eq_false] at m ⊢
  · change ((G⁻¹)ᵀ *ᵥ axis F i) j ≠ 0 at m
    rw [Matrix.mulVec,dot_axis] at m
    exact internal_inverse g₀ i j m
  change (Gᵀ *ᵥ axis F j) i ≠ 0 at m
  rw [Matrix.mulVec,dot_axis] at m
  exact (g₀ j i m).symm

theorem projection (u : IsUnit G) (g₀ : Internal root G) (c₀ : Complete root L) :
    shift (changed (ren u)) (proj L) = proj L := by
  let w := changed (ren u)
  apply LinearMap.ext
  intro p
  obtain ⟨q,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj w) p
  rw [shift_adj]
  apply coef_ext
  intro i
  rw [coef_proj,expand_apply,expand_apply (adj w) q]
  have z : (0:F) = ∑ _ : Dir (Fin n), (0:F) := by simp
  conv => rhs;arg 3;rw [z]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro j _
  rw [coef_proj]
  by_cases y : Radius.coef (adj w (Radius.letter F j)) i = 0
  · simp [y]
  rw [← propext (c₀ _ _ (part_entry u g₀ _ _ y))]
  split <;> simp

end NR15.Sameness
