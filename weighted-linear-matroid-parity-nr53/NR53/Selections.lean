import NR53.Sites

/-! The progress alternative behind W5. -/
set_option autoImplicit false
namespace NR53.Sites
open Finset
variable {v t : ℕ} {x : Sites v}

theorem common_nodes (h : x.Reduced t) (ordinary : ¬x.special t) :
    t ≤ 16*∑ i ∈ x.chosen t, x.excess i ∧
    ∀ i ∈ x.chosen t, x.deg i < x.load i := by
  by_cases g : dense v t
  · rw [chosen,scores,ite_eq_left g]
    constructor
    · have a := x.double_group x.excess
      have b := h.dense
      rcases g with d | d <;> omega
    · intro i hi
      have := ((in_group _ _ _).mp hi).2
      unfold excess at this; omega
  · rw [chosen,scores,ite_eq_right g,ite_eq_right ordinary]
    have a := x.double_group x.surplus
    have b := h.many (by have := h.vertices.1; unfold dense at g; omega)
    have c : 4*(∑ i, x.balanced i) < v := lt_of_not_ge (fun hv => ordinary ⟨g,hv⟩)
    have members (i) (hi : i ∈ x.group x.surplus) : x.deg i < x.load i := by
      have := ((in_group _ _ _).mp hi).2
      unfold surplus at this; split at this <;> omega
    have e : 2 * (∑ i ∈ x.group x.surplus, x.surplus i) ≤
        ∑ i ∈ x.group x.surplus, x.excess i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have := members i hi
      have := h.parity i
      unfold excess surplus
      split <;> omega
    exact ⟨by unfold dense at g; omega,members⟩

theorem nonempty (h : x.Reduced t) : (x.chosen t).Nonempty := by
  by_cases g : x.special t
  · have := (special_nodes g).1
    have := h.vertices.1
    apply card_pos.mp; omega
  · by_contra e
    have := (common_nodes h g).1
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty,mul_zero] at this
    exact Nat.not_le_of_lt h.active this

theorem beneficial (h : x.Reduced t) (i) (a : i ∈ x.chosen t) :
    x.deg i ≤ x.load i := by
  by_cases g : x.special t
  · exact ((special_nodes g).2 i a).2.le
  · exact ((common_nodes h g).2 i a).le

theorem w5 (h : x.Reduced t) (ordinary : ¬x.special t) (δ : ℕ) :
    t*δ ≤ 16*((∑ i ∈ x.chosen t, x.excess i)*δ) := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (common_nodes h ordinary).1

end NR53.Sites
