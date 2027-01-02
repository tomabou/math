import NR15.Exception.Outliers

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

theorem sparse_bound (hk : 0 < k) (d : bad.card ≤ 2000*k^3)
    (c : ∑ t ∈ range s \ bad, weight r A t ≤ 4*(r+s)*k) (b : ℕ) :
    ∑ t ∈ range s, cost r A (chosen b k r s A) t ≤ 8*(r+s)*k := by
  let z := cost r A (chosen b k r s A)
  have y : ∑ t ∈ range s \ bad, z t ≤ 4*(r+s)*k := by
    refine (sum_le_sum ?_).trans c
    intro t _
    dsimp only [z,cost]
    split <;> simp
  have a : ∑ t ∈ range s ∩ bad, z t ≤ 4*(r+s)*k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2000*k^3 by positivity)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _t ∈ range s ∩ bad, 4*(r+s)*k := by
        refine sum_le_sum fun t e => ?_
        have t₀ := mem_range.mp (mem_inter.mp e).1
        dsimp only [z,cost]
        split
        · simp
        next m =>
          rw [chosen_hit t₀] at m
          exact le_of_not_gt (fun w => m (Or.inr w))
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans d)
  change ∑ t ∈ range s, z t ≤ _
  rw [← sum_inter_add_sum_sdiff (range s) bad z]
  exact (Nat.add_le_add a y).trans_eq (by ring)

theorem narrow (q : Few k r s A) (hk : 0 < k) (b : ℕ) :
    Thin b k r s A (chosen b k r s A) := by
  obtain ⟨bad,d,h⟩ := q
  have c := h
  exact ⟨chosen_ok ..,fun z => dense_bound z d c,sparse_bound hk d c b⟩


end NR15.Exception.Kernel
