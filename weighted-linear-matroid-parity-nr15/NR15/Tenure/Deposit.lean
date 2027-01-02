import NR15.Tenure.Latest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tenure

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p d D i j k l s e a h R b u n : ℕ} {c : Mem ℕ}



theorem value_le (k d u : ℕ) (c : Mem ℕ) :
    pool d (revise d k u c) ≤ pool d c + d*u := by
  have eq : pool d c + d*u = ∑ i ∈ range d, (c i + u) := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul];rfl
  rw [eq]
  exact sum_le_sum fun i hi => by rw [revised (mem_range.mp hi)];split <;> omega

theorem deposit (g : latest p c d ≤ k) (u : ℕ) :
    p^(latest p c d) + p * pool d (revise d k u c) ≤
      p * pool d c + 1 + p*d*u := by
  by_cases q : latest p c d = 0
  · have h := Nat.mul_le_mul_left p (value_le k d u c)
    rw [mul_add,← mul_assoc] at h
    rw [q,pow_zero];omega
  have w := latest_le p c d
  let j := latest p c d-1
  have sub : j < d := by unfold j;omega
  have s : j < k := by unfold j;omega
  have z : pool d c + d*u = ∑ i ∈ range d, (c i + u) := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul];rfl
  have e : p^j + pool d (revise d k u c) ≤ pool d c + d*u := by
    have e₁ : ∑ i ∈ range d, (if i = j then p^j else 0) = p^j := by
      rw [sum_ite_eq' _ j]
      exact ite_eq_left (mem_range.mpr sub)
    rw [z,← e₁,pool,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [revised (mem_range.mp hi)]
    by_cases r : i = j
    · subst i
      rw [ite_eq_left rfl,ite_eq_left s,add_zero]
      exact (ran (Nat.pos_of_ne_zero q)).trans (Nat.le_add_right ..)
    rw [ite_eq_right r,zero_add]
    split <;> omega
  have t := Nat.mul_le_mul_left p e
  rw [mul_add,← pow_succ',show j+1 = latest p c d by unfold j;omega,
    mul_add p (pool d c),← mul_assoc p d] at t
  omega


end NR15.Tenure
