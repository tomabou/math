import NR15.Compact.Launch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}

variable {p : Mouth.Scale} {a a₀ a₁ : Ridge.Deck F n} {π : Fin n → ℤ} {χ : Fin n → Bool}
  {h : Fin n} {m : Fin n → ℕ} {w z : Mouth.Glass F} {f : Mem ℤ}
  {L : List (Ridge.Stroke F n)} {G : Matrix (Fin n) (Fin n) F} {X : ℕ → Fin n → F}


theorem ready (y : Rim.Passage p a₀ a₁ χ π L G z w f u b t H N D)
    (δ : ℝ) (A : Grid F) :
    Ready δ (Rim.task p z w f A u b t H) N D
      (bill δ n u b t H N D (Rim.marks p u a₀ a₁ L) (count (index w u))) := by
  obtain ⟨h,e⟩ := y.view
  let v := Rim.task p z w f A u b t H
  have l := y.cleared δ A
  have t₀ : 0 ≤ shortPrice δ (count (index w u)) b t H N 4 D := by
    unfold shortPrice;positivity
  have s₀ := area_one u t
  have s₁ : (Mouth.loopBill n t:ℝ) ≤ bill δ n u b t H N D (Rim.marks p u a₀ a₁ L)
      (count (index w u)) := by
    unfold bill; linarith only [t₀,s₀,
      Nat.cast_nonneg (α:=ℝ) (Rim.loose u b t (Rim.marks p u a₀ a₁ L))]
  have s₂ : (Rim.loose u b t (Rim.marks p u a₀ a₁ L):ℝ) ≤
      bill δ n u b t H N D (Rim.marks p u a₀ a₁ L) (count (index w u)) := by
    unfold bill;linarith only [t₀,s₀,Nat.cast_nonneg (α:=ℝ) (Mouth.loopBill n t)]
  refine ⟨?_,?_,?_,l.draw,ok y A,?_,?_⟩
  · change (Mouth.loopBill w.1.1 t:ℝ) ≤ _
    rwa [y.upper.size]
  · refine le_trans (Nat.cast_le.mpr ?_) s₂
    change Rim.allot false (z,0,0) u b t ≤ _
    rw [Rim.down_fee (s:=(z,0,0)) y.lower y.rows.1 y.span b]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _
  · refine le_trans (Nat.cast_le.mpr ?_) s₂
    change Rim.allot true (w,Mouth.lead p w t) u b t ≤ _
    rw [Rim.up_fee e y.rows.1 b]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) _
  · exact (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_right t₀)
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (zero_le_one.trans s₀))


end NR15.Compact
