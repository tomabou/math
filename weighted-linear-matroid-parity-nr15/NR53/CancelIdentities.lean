import NR53.BiForm
import NR53.Extension

/-! Remove any family of unit columns in a full basis test.
The complementary minor may have no rows or no columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Matrix Finset Module Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  {r p h : ℕ} {A : Mat F r p} {J K : Selection p} {w : Fin p → ℤ}

variable {U R C : Type} [Fintype U] [Fintype R] [Fintype C]

theorem cancel_units (f : R ⊕ U ≃ Fin r) (g : C ⊕ U ≃ ↥K × Bool)
    (v : ∀ j, (selected A K).col (g (.inr j)) = Pi.basisFun F (Fin r) (f (.inr j))) :
    CompletePairs A K ↔ Regular (biForm ((selected A K).submatrix
      (fun i => f (.inl i)) (fun j => g (.inl j)))) := by
  let S : Selection r := univ.image (fun i : U => f (.inr i))
  have m (x : Fin r) : x ∈ S ↔ ∃ i, f (.inr i) = x := by simp [S]
  let e : U ≃ ↥S :=
    Equiv.ofBijective (fun i => (⟨f (.inr i),(m _).mpr ⟨i,rfl⟩⟩ : ↥S))
      ⟨fun i j q => Sum.inr.inj (f.injective (congrArg Subtype.val q)),
        fun x => by obtain ⟨i,u⟩ := (m x.val).mp x.property; exact ⟨i,Subtype.ext u⟩⟩
  have cover (x : Fin r) : x ∉ S ↔ ∃ i, f (.inl i) = x := by
    obtain ⟨i,rfl⟩ := f.surjective x
    rw [m]
    cases i <;> simp
  let Y := fun j : C => (selected A K).col (g (.inl j))
  have cmp : (selected A K).col ∘ g =
      Sum.elim Y (singleColumn F S) ∘ ((Equiv.refl C).sumCongr e) := by
    funext i
    rcases i with i|i
    · rfl
    exact v i
  rw [CompletePairs,free_iff,bi_regular,← linearIndependent_equiv g,cmp,
    linearIndependent_equiv,augment_independent cover]
  have a := Fintype.card_congr f
  have b := Fintype.card_congr g
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe] at a b
  exact and_congr Iff.rfl (by omega)

end NR53.Phys
