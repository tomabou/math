import NR53.SeatsCost
import NR53.SumCode

/-! Window supports are supplied as membership arrays. Sorting by cardinality is stable and uses a linear histogram. Repeated rows and empty supports are permitted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows
open Finset Nested
variable {n m k b p i j r l s h t w : ℕ} {f g : Mem ℕ}
  {A B C : Finset ℕ} {u v : Mem Bool} {R : Mem (Mem Bool)}

def group (n : ℕ) (u : Mem Bool) := (range n).filter (fun i => u i)

theorem mem_group : i ∈ group n u ↔ i < n ∧ u i = true := by simp [group]

def NestedRows (n k : ℕ) (R : Mem (Mem Bool)) :=
  ∀ i < k, ∀ j < k, group n (R i) ⊆ group n (R j) ∨
    group n (R j) ⊆ group n (R i) ∨ Disjoint (group n (R i)) (group n (R j))

def sizes (n k : ℕ) (R : Mem (Mem Bool)) :=
  tab 0 k (fun i => totalN n (fun j => if R i j then 1 else 0))

theorem group_card (n : ℕ) (u : Mem Bool) :
    #(group n u) = totalN n (fun j => if u j then 1 else 0) := by
  rw [totalN,Fin.sum_univ_eq_sum_range (fun j => if u j then 1 else 0)]
  simp [group]

theorem size_at (i₀ : i < k) :
    sizes n k R i = #(group n (R i)) := by rw [sizes,tab_in _ _ i₀,group_card]

theorem sizes_bounded (n k : ℕ) (R : Mem (Mem Bool)) :
    ∀ i < k, sizes n k R i ≤ n := by
  intro i m
  rw [size_at m]
  exact (card_le_card (filter_subset _ (range n))).trans (card_range _).le

theorem NestedRows.separate (h : NestedRows n k R) (a : i < k) (b : j < k)
    (m : sizes n k R i ≤ sizes n k R j) :
    group n (R i) ⊆ group n (R j) ∨ Disjoint (group n (R i)) (group n (R j)) := by
  rcases h i a j b with u | u | u
  · exact Or.inl u
  · rw [size_at a,size_at b] at m
    exact Or.inl (eq_of_subset_of_card_le u m).symm.subset
  · exact Or.inr u

end NR53.Windows
