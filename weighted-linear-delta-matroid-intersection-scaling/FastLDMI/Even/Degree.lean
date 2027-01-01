import FastLDMI.Even.Four
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open MvPolynomial
variable {a b z : MvPolynomial V K} {c : K}


/-- At least one monomial has degree ≥ d − l. Zero has no supporting term. -/
def reaches (d l : ℕ) (a : MvPolynomial V K) :=
  a ≠ 0 ∧ d ≤ a.totalDegree+l

theorem of_add (u : reaches m l (a+b)) : reaches m l a ∨ reaches m l b := by
  by_cases x : a = 0
  · exact Or.inr (by simpa [x] using u)
  by_cases y : b = 0
  · exact Or.inl (by simpa [y] using u)
  have := totalDegree_add a b
  by_cases j : m ≤ a.totalDegree+l
  · exact .inl ⟨x,j⟩
  have := u.2
  exact .inr ⟨y,by omega⟩

theorem of_sub (u : reaches m l (a-b)) : reaches m l a ∨ reaches m l b := by
  rw [sub_eq_add_neg] at u
  simpa [reaches] using of_add u

theorem reaches.mono (u : reaches m l a) (v : a.support ⊆ b.support) : reaches m l b := by
  refine ⟨?_,u.2.trans (Nat.add_le_add_right (totalDegree_le_of_support_subset v) _)⟩
  intro h
  simp [h] at v
  exact u.1 v

theorem split (f : p ∉ a.vars) :
    reaches m l (a+X p*b) ↔ reaches m l a ∨ reaches m l (X p*b) := by
  refine ⟨of_add,?_⟩
  rintro (u|u) <;> refine u.mono ?_ <;> intro t w
  · have g : p ∉ t.support := fun k => f ((mem_vars _).mpr ⟨t,w,k⟩)
    rw [mem_support_iff,coeff_add,coeff_X_mul',if_neg g,add_zero]
    exact mem_support_iff.mp w
  rw [mem_support_iff,coeff_X_mul'] at w
  split at w
  · rename_i y
    have v : t ∉ a.support := fun k => f ((mem_vars _).mpr ⟨t,k,y⟩)
    rw [mem_support_iff,not_not] at v
    rw [mem_support_iff,coeff_add,v,zero_add,coeff_X_mul',if_pos y]
    exact w
  exact (w rfl).elim

theorem scale (e : c ≠ 0) (a : MvPolynomial V K) :
    reaches m l (C c * a) ↔ reaches m l a := by
  have v : (C c : MvPolynomial V K) ≠ 0 := by simpa using e
  by_cases g : a = 0
  · simp [g,reaches]
  simp [reaches,totalDegree_mul_of_isDomain v g,g,e]

theorem up (p : V) (a : MvPolynomial V K) :
    reaches (m+1) l (X p * a) ↔ reaches m l a := by
  by_cases g : a = 0
  · simp [g,reaches]
  simp [reaches,totalDegree_mul_of_isDomain (X_ne_zero p) g,g]
  omega


end
end FastLDMI.Even
