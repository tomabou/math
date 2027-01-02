import NR15.Root.HighMotion

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Sparse
open NR53.Sites
variable {v t h : ℕ} {x : NR53.Sites v} {mass : Fin v → ℕ}

abbrev keep (mass : Fin v → ℕ) (h : ℕ) := fun i => mass i ≤ h

def group (x : NR53.Sites v) (t : ℕ) (mass : Fin v → ℕ) (h : ℕ) :=
  (x.chosen t).filter (keep mass h)

theorem old (red : x.Reduced t) (ord : ¬Root.Sites.common x t) :
    x.special t := by
  have a := Root.Sites.sparse red ord
  have b := red.dense
  unfold Root.Sites.common at ord
  exact ⟨by unfold dense;omega,by omega⟩

theorem count (red : x.Reduced t) (ord : ¬Root.Sites.common x t)
    (small : 64*(∑ i, mass i) ≤ t*h) :
    v ≤ 8*(group x t mass h).card := by
  have s := old red ord
  have z : x.chosen t = x.group x.balanced := by simp [chosen,scores,s.1,s]
  have l : (∑ i ∈ x.group x.balanced, x.balanced i) = (x.chosen t).card := by
    rw [← z]
    calc
      _ = ∑ _i ∈ x.chosen t, 1 :=
        sum_congr rfl (fun i hi => ite_eq_left ((special_nodes s).2 i hi))
      _ = _ := by simp
  have b := x.double_group x.balanced
  rw [l] at b
  obtain ⟨gt,a⟩ := Root.Sites.sparse red ord
  let d := (x.chosen t).filter (fun i => ¬keep mass h i)
  have n : (group x t mass h).card + d.card = (x.chosen t).card :=
    card_filter_add_card_filter_not _
  by_cases y : h = 0
  · subst h;simp at small
    have r : d = ∅ := by ext i;simp [d,keep,small i]
    rw [r,card_empty] at n;omega
  have c : d.card*h ≤ ∑ i, mass i := by
    rw [← Nat.nsmul_eq_mul,←sum_const]
    exact (sum_le_sum (fun i hi => le_of_not_ge (mem_filter.mp hi).2)).trans
      (sum_le_sum_of_subset (subset_univ _))
  have r : 64*d.card ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero y)
    rw [mul_assoc];exact (Nat.mul_le_mul_left 64 c).trans small
  omega

end Sparse
end NR15.Root.High
