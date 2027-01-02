import NR15.Shear.Key

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

theorem side (d : Loose x q) (h : i < size x) (b : t ≤ len x)
    (a : (seen x i t).2.1 = true) : (seen x i t).2.2 ≤ q 0 i := by
  induction t with
  | zero => cases a
  | succ t ih =>
    have m : (seen x i t).1 = false → coef x i t ≠ 0 → (bands x t).1 ≤ q 0 i := by
      intro e z
      have w := d.cover t b i h z
      rw [const_before d h (by omega) e] at w
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp w).1
    rw [seen_next,save] at a ⊢
    split_ifs at a ⊢
    all_goals first | exact ih (by omega) a | exact ih (by omega) (by tauto) | exact m (Bool.eq_false_iff.mpr (by assumption)) (by assumption)

theorem growing (h : (seen x i t).2.1 = true) (e : t ≤ u) :
    (seen x i u).2.1 = true ∧ (seen x i t).2.2 ≤ (seen x i u).2.2 := by
  induction u, e using Nat.le_induction with
  | base => exact ⟨h,le_rfl⟩
  | succ u _ a =>
    rw [seen_next,save]
    split_ifs <;> simp_all only [true_and,and_self] <;> omega

theorem lower_bound (z : Regular x) (t₁ : t < len x)
    (a : (seen x i t).1 = false) (e : coef x i t ≠ 0) :
    (seen x i (len x)).2.1 = true ∧ (bands x t).1 ≤ initial x i := by
  have y : tip x t ≠ i := fun g => e (g ▸ z.diag _ t₁)
  have b : (seen x i (t+1)).2.1 = true ∧ (bands x t).1 ≤ (seen x i (t+1)).2.2 := by
    rw [seen_next,save]
    simp only [a,Bool.false_eq_true,↓reduceIte,y,e,true_and]
    split
    · rename_i s; exact s.2
    · exact le_rfl
  exact ⟨(growing b.1 t₁).1,b.2.trans (growing b.1 t₁).2⟩


end NR15.Shear
