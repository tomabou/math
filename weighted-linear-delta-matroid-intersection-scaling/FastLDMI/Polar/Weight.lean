import FastLDMI.Polar.Filter

/-!
# Weight of complementary coordinates and the tight part of an inverse
-/

open Matrix Finset
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {a b : V → ℤ} {A : Matrix V V K}

theorem full_term (d : A.det ≠ 0) : ∃ σ : Equiv.Perm V, ∀ i, A (σ i) i ≠ 0 := by
  by_contra h
  apply d
  rw [Matrix.det_apply']
  refine sum_eq_zero fun σ _ => ?_
  have bad : ∏ i, A (σ i) i = 0 := by
    by_contra z
    exact h ⟨σ,fun i => prod_ne_zero_iff.mp z _ (mem_univ i)⟩
  rw [bad,mul_zero]

theorem term_le (h : Respects a b A) (d : A.det ≠ 0) : ∑ i, a i ≤ ∑ i, b i := by
  obtain ⟨σ,f⟩ := full_term d
  rw [← Equiv.sum_comp σ a]
  exact sum_le_sum fun i _ => h (f i)

omit [DecidableEq V] in
theorem term_eq (h : Respects a b A) (eq : ∑ i, a i = ∑ i, b i)
    (σ : Equiv.Perm V) (t : ∏ i, A (σ i) i ≠ 0) (i) : a (σ i) = b i := by
  have g := prod_ne_zero_iff.mp t
  have u (j : V) (hj : j ∈ univ) := h (g j hj)
  by_contra bad
  have lt := sum_lt_sum u ⟨i,mem_univ i,lt_of_le_of_ne (u _ (mem_univ i)) bad⟩
  rw [Equiv.sum_comp σ a] at lt
  exact lt.ne eq

namespace Respects
theorem det_lead (h : Respects a b A) (eq : ∑ i, a i = ∑ i, b i) :
    (lead a b A).det = A.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  congr 1
  by_cases nz : ∏ i, A (σ i) i ≠ 0
  · exact prod_congr rfl fun i _ => lead_eq (term_eq h eq σ nz i)
  · rw [not_ne_iff.mp nz]
    by_contra z
    apply nz
    rw [prod_ne_zero_iff]
    intro i hi e
    have u := prod_ne_zero_iff.mp z i hi
    exact u (by simp [lead_apply,e])

theorem inv (h : Respects a b A) (eq : ∑ i, a i = ∑ i, b i) :
    Respects b a A⁻¹ := by
  intro i j nz
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply] at nz
  let f := fun k => if k = j then b i else a k
  have x : Respects f b (A.updateRow j (Pi.single i 1)) := by
    intro k l n
    by_cases e : k = j
    · subst k
      rw [updateRow_self] at n
      have t : l = i := by by_contra y; exact n (by simp [y])
      simp [f,t]
    · rw [updateRow_ne e] at n
      rw [show f k = a k from if_neg e]; exact h n
  have le := term_le x (mul_ne_zero_iff.mp nz).2
  rw [← eq,← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ a (mem_univ j)] at le
  have s : ∑ k ∈ univ.erase j, f k = ∑ k ∈ univ.erase j, a k :=
    sum_congr rfl fun k hk => if_neg (mem_erase.mp hk).1
  rw [s,show f j = b i from if_pos rfl] at le
  exact le_of_add_le_add_right le

theorem lead_inv (h : Respects a b A) (eq : ∑ i, a i = ∑ i, b i)
    (d : IsUnit A.det) : lead b a A⁻¹ = (lead a b A)⁻¹ := by
  have y := (h.inv eq).lead_mul h
  rw [nonsing_inv_mul _ d,lead_one] at y
  have k : IsUnit (lead a b A).det := by rw [h.det_lead eq]; exact d
  calc
    _ = lead b a A⁻¹ * (lead a b A * (lead a b A)⁻¹) := by rw [mul_nonsing_inv _ k,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,← y,one_mul]

end Respects
end FastLDMI.Polar
