import NR53.RowGauge

/-! Count different new pins by a sum of increments, with one
strictly increasing axis needed per pin. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Stages.Stage
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable {a b c : Stage I} {p q : I → ℤ} {i j : I}

theorem pay_increments (a b : I → ℕ) (f : I → I) (L : Finset I)
    (h : ∀ i, a i ≤ b i)
    (charge : ∀ j ∈ L, ∃ i, f i = j ∧ a i < b i) :
    L.card + ∑ i, a i ≤ ∑ i, b i := by
  let U := univ.filter (fun i => a i < b i)
  have s : L ⊆ U.image f := by
    intro j e
    obtain ⟨i,l,z⟩ := charge j e
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,z⟩,l⟩
  calc
    _ ≤ U.card + ∑ i, a i := Nat.add_le_add ((card_le_card s).trans card_image_le) le_rfl
    _ = ∑ i, ((if a i < b i then 1 else 0) + a i) := by
      rw [sum_add_distrib,← sum_filter]
      simp [U]
    _ ≤ _ := sum_le_sum fun i _ => by have := h i; split <;> omega
end NR53.Stages.Stage
