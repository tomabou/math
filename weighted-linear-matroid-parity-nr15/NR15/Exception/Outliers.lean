import NR15.Exception.Choice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


variable {bad : Finset ℕ}

theorem total_weight (r s : ℕ) (bad : Finset ℕ) (A : Grid F) :
    ∑ t ∈ range s \ bad, weight r A t =
      ∑ i ∈ range r, ((range s \ bad).filter (fun t => A t i ≠ 0)).card := by
  simp only [weight,live_card,card_filter]
  rw [sum_comm]

theorem dense_bound (z : k^8 ≤ b) (d : bad.card ≤ 2000*k^3)
    (c : ∑ t ∈ range s \ bad, weight r A t ≤ 4*(r+s)*k) :
    count (chosen b k r s A) ≤ 4000*k^3 := by
  let S := (range s).filter (fun t => mask (chosen b k r s A) t)
  let p := 2000*k^3
  have w : S \ bad ⊆ range s \ bad := sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)
  have v : (S \ bad).card ≤ p := by
    by_contra! big
    have ne : (S \ bad).Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le p) big)
    have y : ∑ _t ∈ S \ bad, 4*(r+s)*k < ∑ t ∈ S \ bad, p * weight r A t := by
      apply sum_lt_sum_of_nonempty ne
      intro t t₀
      obtain ⟨rt,ht⟩ := mem_filter.mp (mem_sdiff.mp t₀).1
      exact ((chosen_hit (mem_range.mp rt) A b k r).mp ht).resolve_left z.not_gt
    rw [sum_const,smul_eq_mul,← mul_sum] at y
    exact (not_lt_of_ge (calc
      _ ≤ p * (4*(r+s)*k) := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset w).trans c)
      _ ≤ _ := Nat.mul_le_mul_right _ big.le)) y
  have h₀ : S.card ≤ (S \ bad).card + bad.card :=
    (card_le_card (show S ⊆ S \ bad ∪ bad from fun t ht => by
      by_cases e : t ∈ bad
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨ht,e⟩))).trans (card_union_le _ _)
  refine (chosen_ok A b k r s).size.trans_le ?_
  change S.card ≤ _
  dsimp [p] at v
  omega


end NR15.Exception.Kernel
