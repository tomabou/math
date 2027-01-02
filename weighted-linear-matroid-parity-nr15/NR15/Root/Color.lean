import NR15.Root.Epoch
import NR53.Graded

/-! Grade of the inner inverse, long factor and physical readout.
Nothing relies on the two signs being distinct in the field. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Schur
open NR53 NR53.Skew NR53.Wedge Matrix Finset
variable {F I V : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B : Matrix I I F} {Q S : Finset I} {b g w z : ℕ}
  {γ : I → V} {σ : V → V}

theorem inverse_grade (h : Graded A γ σ) (e : Function.Involutive σ)
    (r : Regular A) : Graded A⁻¹ γ σ := by
  classical
  let U : Matrix I I F := Matrix.of fun i j => if γ j = σ (γ i) then A⁻¹ i j else 0
  have id := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp r))
  have prod : A * U = 1 := by
    ext i j
    have t (k : I) : A i k * U k j =
        if γ j = γ i then A i k * A⁻¹ k j else 0 := by
      by_cases v : A i k = 0
      · simp [v]
      simp [U,h _ _ v,e (γ i),mul_ite]
    rw [Matrix.mul_apply]
    simp_rw [t]
    by_cases q : γ j = γ i
    · simp only [q,↓reduceIte]
      rw [← Matrix.mul_apply,id]
    have n : i ≠ j := fun eq => q (eq ▸ rfl)
    simp [q,n]
  intro i j n
  by_contra ne
  apply n
  rw [Matrix.inv_eq_right_inv prod,show U i j = _ from ite_eq_right ne]

theorem factor_grade (h : Graded A γ σ) (e : Function.Involutive σ)
    (r : Nonsingular A Q) (i : I) (j : ↥Q) (x : left A Q i j ≠ 0) : γ j.val = γ i := by
  rw [left,Matrix.mul_apply] at x
  obtain ⟨k,_,nz⟩ := exists_ne_zero_of_sum_ne_zero x
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp nz
  have y : Graded (block A Q) (γ ∘ Subtype.val) σ := h.sub _
  have t : γ j.val = σ (γ k.val) := inverse_grade y e (nonsingular_iff.mp r) k j q
  rw [t,h i k.val p,e _]

theorem residual_grade (h : Graded A γ σ) (e : Function.Involutive σ)
    (r : Nonsingular A Q) : Graded (residual A Q) γ σ := by
  intro i j x
  by_cases n : A i j = 0
  · rw [residual,Matrix.sub_apply,n,zero_sub,neg_ne_zero,Matrix.mul_apply] at x
    obtain ⟨k,_,nz⟩ := exists_ne_zero_of_sum_ne_zero x
    obtain ⟨p,q⟩ := mul_ne_zero_iff.mp nz
    rw [h k.val j q,factor_grade h e r i k p]
  exact h i j n

theorem Epoch.colors (a : Epoch A B Q S g z b w) (h : Graded A γ σ)
    (e : Function.Involutive σ) (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S)
    (x : B i j ≠ 0) : γ j = σ (γ i) := by
  rw [a.we4.2.2 i hi j hj] at x
  exact residual_grade h e a.invariant.1.regular _ _ x

end NR15.Root.Schur
