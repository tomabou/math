import NR53.WindowLayout

/-! Enumerating update names loses no active term and introduces no duplicate. A name can be skipped exactly when its contribution is zero in the chosen output row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows
open Finset Nested
variable {n m k b p i j r l s h t w : ℕ} {f g : Mem ℕ}
  {A B C : Finset ℕ} {u v : Mem Bool} {R : Mem (Mem Bool)}

variable {d : Ids} {V : Type} [AddCommMonoid V]

theorem list_sum (q : Lists u k d) (f : ℕ → V) :
    (∑ i : Fin d.1, f (d.2 i.val)) = ∑ j ∈ group k u, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (d.2 i))]
  refine sum_bij (fun i _ => d.2 i) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun i e => mem_group.mpr (q.valid i (mem_range.mp e))
  · exact fun i a j b => q.inject i (mem_range.mp a) j (mem_range.mp b)
  · intro i e
    obtain ⟨a,b⟩ := mem_group.mp e
    obtain ⟨j,h,y⟩ := q.all i a b
    exact ⟨j,mem_range.mpr h,y⟩

theorem list_card (q : Lists u k d) : d.1 = #(group k u) := by
  simpa using list_sum q (fun _ => (1:ℕ))

theorem list_all (q : Lists u k d) (f : ℕ → V)
    (h : ∀ i < k, f i ≠ 0 → u i = true) :
    (∑ i : Fin d.1, f (d.2 i.val)) = ∑ j : Fin k, f j.val := by
  rw [list_sum q,Fin.sum_univ_eq_sum_range f]
  apply sum_subset (filter_subset _ _)
  intro i b a
  by_contra v
  exact a (mem_group.mpr ⟨mem_range.mp b,h _ (mem_range.mp b) v⟩)

end NR53.Windows
