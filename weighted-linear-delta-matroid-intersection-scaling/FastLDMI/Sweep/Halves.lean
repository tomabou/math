import FastLDMI.Sweep.Rate

/-!
# Splitting an ordered schedule

Both subintervals preserve the order, including repeated hub indices.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

def early (k : ℕ) := k/2
def late (k : ℕ) := k-k/2

theorem early_lt (h : 1 < k) : early k < k := by unfold early; omega
theorem late_lt (h : 1 < k) : late k < k := by unfold late; omega
theorem early_pos (h : 1 < k) : 0 < early k := by unfold early; omega
theorem late_pos (h : 1 < k) : 0 < late k := by unfold late; omega

theorem early_late (k : ℕ) : early k + late k = k := by unfold early late; omega

def before (k : ℕ) (i : Fin (early k)) : Fin k :=
  ⟨i.val,by have := early_late k; omega⟩
def after (k : ℕ) (j : Fin (late k)) : Fin k :=
  ⟨early k+j.val,by have := early_late k; omega⟩

theorem before_inj (k : ℕ) : Function.Injective (before k) := fun _ _ e =>
  Fin.ext (congrArg (@Fin.val k) e)

theorem after_inj (k : ℕ) : Function.Injective (after k) := fun _ _ e =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem before_lt (i j : Fin (early k)) : before k i < before k j ↔ i < j := Iff.rfl

theorem after_lt (i j : Fin (late k)) : after k i < after k j ↔ i < j :=
  Nat.add_lt_add_iff_left ..

theorem ordered (i : Fin (early k)) (j : Fin (late k)) : before k i < after k j :=
  i.isLt.trans_le (Nat.le_add_right _ _)

theorem split_sum {F : Type} [AddCommMonoid F] (x : Fin k → F) :
    (∑ i, x i) = (∑ i, x (before k i)) + (∑ j, x (after k j)) := by
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin k => i.val < early k) x]
  congr 1
  · symm
    exact sum_bij (fun i _ => before k i)
      (fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩)
      (fun _ _ _ _ e => before_inj k e)
      (fun i e => ⟨⟨i.val,(mem_filter.mp e).2⟩,mem_univ _,Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · symm
    refine sum_bij (fun i _ => after k i)
      (fun i _ => mem_filter.mpr ⟨mem_univ _,Nat.not_lt.mpr (Nat.le_add_right _ _)⟩)
      (fun _ _ _ _ e => after_inj k e) ?_ (fun _ _ => rfl)
    intro i e
    have h := (mem_filter.mp e).2
    have v := early_late k
    exact ⟨⟨i.val-early k,by omega⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))⟩

omit [Field K] in
theorem Scheme.split (S : Scheme K k n) :
    S.exceptions = (S.restrict (before k)).exceptions + (S.restrict (after k)).exceptions := by
  have f {m : ℕ} (S : Scheme K m n) : S.exceptions = ∑ i, if S.broad i then 1 else (0:ℕ) := by
    rw [← sum_filter]; simp [exceptions,mask]
  rw [f,f,f,split_sum]
  rfl

def merge {B : Type} (l : Fin (early k) → B) (r : Fin (late k) → B) (i : Fin k) :=
  if h : i.val < early k then l ⟨i.val,h⟩ else r ⟨i.val-early k,by have := early_late k; omega⟩

theorem merge_before {B : Type} (l : Fin (early k) → B) (r : Fin (late k) → B)
    (i : Fin (early k)) : merge l r (before k i) = l i := by
  simp [merge,before,i.isLt]

theorem merge_after {B : Type} (l : Fin (early k) → B) (r : Fin (late k) → B)
    (i : Fin (late k)) : merge l r (after k i) = r i := by simp [merge,after]

theorem halves (i : Fin k) : (∃ j, i = before k j) ∨ (∃ j, i = after k j) := by
  by_cases h : i.val < early k
  · exact Or.inl ⟨⟨i.val,h⟩,rfl⟩
  · have := early_late k
    exact Or.inr ⟨⟨i.val-early k,by omega⟩,Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)).symm⟩

end
end FastLDMI.Sweep
