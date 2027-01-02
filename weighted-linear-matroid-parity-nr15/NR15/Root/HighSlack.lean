import NR15.Root.HighHalo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Halo
variable {I K : Type} (a : Halo I K) {t b : ℕ} {i j : I} {u v x : ℤ}

theorem descend (b₀ : t ≤ b) (x : b ≤ a.level i) (j : I) :
    a.toll (b-t) i j = 0 ∨ a.toll (b-t) i j + t ≤ a.toll b i j := by
  unfold toll rem
  by_cases e : a.site i = a.site j
  · rw [ite_eq_left e,ite_eq_left e]
    by_cases q : b-t ≤ a.level j
    · by_cases r : a.level j = 0 ∨ b = 0
      · have w : b-t = 0 := by omega
        right
        simp only [abs_eq_max_neg]
        omega
      left
      rw [a.common i j (by omega) (by omega) e]
      simp only [abs_eq_max_neg]
      omega
    right
    simp only [abs_eq_max_neg]
    omega
  right
  rw [ite_eq_right e,ite_eq_right e]
  omega

theorem advance (b₀ : t ≤ b) (p : u = -1 → b ≤ a.level i) (q : v = -1 → b ≤ a.level j)
    (f : -1 ≤ u) (g : -1 ≤ v) (r : a.toll b i j ≤ x) (s : 0 ≤ x + (t:ℤ)*(u+v)) :
    a.toll (b-t) i j ≤ x + (t:ℤ)*(u+v) := by
  by_cases h : u + v ≥ 0
  · exact (a.sub (Nat.sub_le ..) i j).trans (r.trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) h)))
  rcases (show u = -1 ∧ v = -1 ∨ u = -1 ∧ v = 0 ∨ u = 0 ∧ v = -1 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have m := p rfl
    have n := q rfl
    simp only [mul_add,mul_neg,mul_one] at s ⊢
    by_cases z : b = 0
    · subst b;rw [Nat.eq_zero_of_le_zero b₀];simpa using r
    unfold toll rem at r ⊢
    by_cases a' : a.site i = a.site j
    · rw [ite_eq_left a',a.common i j (by omega) (by omega) a']
      simp only [abs_eq_max_neg]
      omega
    rw [ite_eq_right a'] at r ⊢
    omega
  · have k := a.descend b₀ (p rfl) j
    simp only [add_zero,mul_neg,mul_one] at s ⊢
    omega
  have k := a.descend b₀ (q rfl) i
  rw [a.symm _ j i,a.symm _ j i] at k
  simp only [zero_add,mul_neg,mul_one] at s ⊢
  omega

end Halo
end NR15.Root.High
