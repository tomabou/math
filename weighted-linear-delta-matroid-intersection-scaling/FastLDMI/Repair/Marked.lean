import FastLDMI.Repair.Common

/-! # The joint-vanishing implication for marked branches -/
open Finset LDMI
namespace FastLDMI.Repair
open scoped Classical
noncomputable section
variable {K A M T E : Type} [Field K] {I : Finset A}
  {t : Finset T} {bad : A → T → Prop} {c : T → K}
  {D : Finset M} {fees : Finset M → ℤ} {probe block : Finset M → K}
  {b : ℤ}

/-- Only the zero or nonzero status of probe and block is relevant. -/
structure Separation (D : Finset M) (fees : Finset M → ℤ) (b : ℤ)
    (probe block : Finset M → K) : Prop where
  full : probe D ≠ 0
  tight : fees D + b = 0
  strict : ∀ U, U ⊂ D → probe U ≠ 0 → 0 < fees U + b
  lower : ∀ U, block U ≠ 0 → 0 ≤ fees U

/-- Data obtained by cutting at all the prescribed empty outputs. -/
structure Split (D : Finset M) (fees : Finset M → ℤ) (J : Finset A)
    (probe block : Finset M → K) (x : K) where
  outside : Finset M
  inside : A → Finset M
  factor : K
  proper : outside ⊂ D
  additive : fees D = fees outside + ∑ a ∈ J, fees (inside a)
  formula : x = factor * probe outside * ∏ a ∈ J, block (inside a)

theorem Separation.empty {J : Finset A} {x : K} (p : Separation D fees b probe block)
    (v : Split D fees J probe block x) : x = 0 := by
  by_contra h
  rw [v.formula] at h
  have g : probe v.outside ≠ 0 := fun e => h (by rw [e,mul_zero,zero_mul])
  have u : 0 ≤ ∑ a ∈ J, fees (v.inside a) := by
    refine sum_nonneg fun a y => p.lower _ ?_
    intro e
    exact h (by rw [prod_eq_zero y e,mul_zero])
  have s := p.strict v.outside v.proper g
  have l := p.tight
  rw [v.additive] at l
  omega

theorem Separation.through (p : Separation D fees b probe block)
    (base : ∑ x ∈ t, c x = probe D)
    (cut : ∀ J ⊆ I, J.Nonempty → Nonempty (Split D fees J probe block
      (∑ x ∈ require t J bad, c x))) :
    ∃ x ∈ t, c x ≠ 0 ∧ ∀ a ∈ I, ¬ bad a x := by
  apply simultaneous (show ∑ x ∈ t, c x ≠ 0 by rw [base]; exact p.full)
  intro J h z
  obtain ⟨s⟩ := cut J h z
  exact p.empty s

/-- One simultaneous witness pays for all the marked paths. -/
theorem Separation.loss (p : Separation D fees b probe block)
    (base : ∑ x ∈ t, c x = probe D)
    (cut : ∀ J ⊆ I, J.Nonempty → Nonempty (Split D fees J probe block
      (∑ x ∈ require t J bad, c x)))
    (loss : T → E → ℕ) (h : Finset E) (B : ℕ)
    (budget : ∀ x ∈ t, c x ≠ 0 → (∑ i ∈ h, loss x i) ≤ B) :
    ∃ x ∈ t, c x ≠ 0 ∧ (∀ a ∈ I, ¬bad a x) ∧ (∑ i ∈ h, loss x i) ≤ B := by
  obtain ⟨x,m,n,q⟩ := p.through base cut
  exact ⟨x,m,n,q,budget x m n⟩

end
end FastLDMI.Repair
