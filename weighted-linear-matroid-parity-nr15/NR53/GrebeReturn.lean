import NR53.GrebePositions
import NR53.GrebePowers

/-! The physical row and column replies pay exactly for the selected owners. Their disjoint union is the mask sent to the parent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Wedge Wedge.Recover Substitute Substitute.Pool
variable {V : Type} [Fintype V] {k : V → ℕ} {K u : ℕ} {s : ℝ}
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Pool F} {E : Grid F} {g f : Child F IDs} {o : Results F IDs} {p N : ℕ}
  {A Z : Type} {M : Meaning F IDs V A Z}
  {e : Fin X.n ⊕ Fin X.n ≃ A}

theorem charge_forest (h : 1 ≤ s) (d : Y.n = X.n) (a : M.Placed X Y e)
    (r : Pool.Solved X Y E noneChosen noneChosen g f o) (b : 0 < Fintype.card V)
    (v : (↑(univ : Finset V) : Set V).PairwiseDisjoint (M.ids e o p))
    (q : ∀ i, (M.ids e o p i).Nonempty) :
    excess s (Fintype.card V) + Pool.charges p X.n Y.n o (excess s) ≤
      excess s (chosen p (collect p X.n o)).card := by
  rw [Meaning.charge_eq d a r _ _ (excess_zero h),Meaning.union_eq d a r,card_biUnion v]
  exact excess_forest h rfl (fun i => card_pos.mpr (q i)) b

/-! At the root some selected candidates may return the empty mask. Only children with nonempty output spend any surplus. -/
theorem root_excess (h : 1 ≤ s) (k : V → ℕ) :
    ∑ i, excess s (k i) ≤ excess s (∑ i, k i) := by
  have a (i : V) : k i ≤ ∑ j, k j := single_le_sum (fun j _ => Nat.zero_le (k j)) (mem_univ i)
  have b : ∑ i, (k i - 1) ≤ (∑ i, k i) - 1 := by
    by_cases e : ∃ i, 0 < k i
    · obtain ⟨i,p⟩ := e
      have v : (∑ i, (k i - 1)) < ∑ i, k i :=
        sum_lt_sum (fun _ _ => Nat.sub_le ..) ⟨i,mem_univ _,by omega⟩
      omega
    push Not at e
    simp [fun i => Nat.eq_zero_of_le_zero (e i)]
  unfold excess
  refine (sum_le_sum fun i _ => from_total h (Nat.sub_le_sub_right (a i) 1)).trans ?_
  rw [← sum_mul,← Nat.cast_sum,← linear_total h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)

theorem root_charges (h : 1 ≤ s) (d : Y.n = X.n) (a : M.Placed X Y e)
    (r : Pool.Solved X Y E noneChosen noneChosen g f o)
    (v : (↑(univ : Finset V) : Set V).PairwiseDisjoint (M.ids e o p)) :
    excess s 0 + Pool.charges p X.n Y.n o (excess s) ≤
      excess s (chosen p (collect p X.n o)).card := by
  rw [excess_zero h,zero_add,Meaning.charge_eq d a r _ _ (excess_zero h),
    Meaning.union_eq d a r,card_biUnion v]
  exact root_excess h _

end NR53.Recovery
