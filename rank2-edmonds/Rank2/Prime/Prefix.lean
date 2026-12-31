import Rank2.Prime.Consistent

/-! A finite prefix telescoping identity for a sequence of one-dimensional updates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {K I : Type} [Field K]

theorem update_product (S : Finset I) (w : I → ℕ) (hw : Function.Injective w)
    (y z : I → K) (c : K) (h : ∀ i ∈ S, c + ∑ j ∈ S, (if w j < w i then y j else 0) + y i =
      (c + ∑ j ∈ S, (if w j < w i then y j else 0)) * z i) :
    c + ∑ j ∈ S, y j = c * ∏ j ∈ S, z j := by
  classical
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases he : S.Nonempty
    · obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image S w he
      have hstep (i : I) (hi : i ∈ S.erase u) :
          c + ∑ j ∈ S.erase u, (if w j < w i then y j else 0) + y i =
            (c + ∑ j ∈ S.erase u, (if w j < w i then y j else 0)) * z i := by
        have h' := h i (Finset.mem_of_mem_erase hi)
        rw [←Finset.sum_erase_add _ _ hu,ite_eq_right
          (not_lt.mpr (hmax i (Finset.mem_of_mem_erase hi))),add_zero] at h'
        exact h'
      have hu' : ∑ j ∈ S, (if w j < w u then y j else 0) = ∑ j ∈ S.erase u, y j := by
        rw [←Finset.sum_erase_add _ _ hu,ite_eq_right (lt_irrefl _),add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        exact ite_eq_left (lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
          (hw.ne (Finset.mem_erase.mp hj).1))
      have ht := h u hu
      rw [hu'] at ht
      rw [←Finset.sum_erase_add _ _ hu,←add_assoc,ht,ih _ (Finset.erase_ssubset hu) hstep,
        mul_assoc,Finset.prod_erase_mul _ _ hu]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp

end Rank2.Prime
