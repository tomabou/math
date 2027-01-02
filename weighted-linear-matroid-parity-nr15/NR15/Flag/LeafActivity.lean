import NR53.ActivityPotential

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Activity
open Finset Classical Skew.Hubs Stages
variable {I : Type} [Fintype I] [DecidableEq I] {M : Finset I}
  {a b c : Stage I} {i j : I} {f g : I → I} {p q : I → ℤ}


variable {f g : I → Prop}

theorem credit_le_fourteen (a : Stage I) (p : I → ℤ) (i : I) : credit a p i ≤ 14 := by
  unfold credit weight
  by_cases t : Higher a p i
  · have := t.2.1
    rw [ite_eq_left t]
    split <;> omega
  rw [ite_eq_right t]
  split <;> omega

def supply (M : Finset I) (a : Stage I) (p : I → ℤ) (f : I → Prop) :=
  budget M a p + #(M.filter f)

theorem supply_bound (M : Finset I) (a : Stage I) (p : I → ℤ) (f : I → Prop) :
    #(M.filter (Falling a)) + supply M a p f ≤ 18 * #M := by
  have t : ∑ i ∈ M, credit a p i ≤ ∑ _i ∈ M, 14 :=
    sum_le_sum fun i _ => credit_le_fourteen a p i
  rw [sum_const,smul_eq_mul] at t
  have h := card_image_le (s:=M) (f:=hot a)
  have q := card_filter_add_card_filter_not (s:=M) (Falling a)
  have u := card_filter_le M f
  unfold supply budget amount
  omega

def Honored (M : Finset I) (a c : Stage I) (p q : I → ℤ) (f g : I → Prop) :=
  ∀ i ∈ M, lost a c i → credit c q i = credit a p i → (f i → g i) →
    splitAt M (hot a) (hot c) i ∨ splitAt M (cold c) (cold a) i

theorem Step.drop (v : Step a c) (u₀ : ∀ i, credit c q i ≤ credit a p i)
    (u₁ : ∀ i, g i → f i) (b : Honored M a c p q f g) :
    #(M.filter (lost a c)) + amount M c q + #(M.filter g) ≤ amount M a p + #(M.filter f) := by
  let u := splitAt M (hot a) (hot c)
  let d := splitAt M (cold c) (cold a)
  have h : ∑ i ∈ M, ((if lost a c i then 1 else 0) + credit c q i + (if g i then 1 else 0)) ≤
      ∑ i ∈ M, (credit a p i + (if u i then 1 else 0) + (if d i then 1 else 0) +
        (if f i then 1 else 0)) := by
    apply sum_le_sum
    intro i e
    have r := u₀ i
    have y : lost a c i → credit c q i = credit a p i → (f i → g i) → u i ∨ d i := b i e
    have v₁ := u₁ i
    have z : (if g i then 1 else 0:ℕ) ≤ (if f i then 1 else 0) := by
      split_ifs <;> first | omega | tauto
    by_cases w : lost a c i ∧ credit c q i = credit a p i
    · by_cases t : f i → g i
      · rw [ite_eq_left w.1]
        rcases y w.1 w.2 t with m|m <;> rw [ite_eq_left m] <;> omega
      rw [ite_eq_left w.1,ite_eq_left (not_imp.mp t).1,ite_eq_right (not_imp.mp t).2]
      omega
    by_cases t : lost a c i
    · rw [ite_eq_left t]
      have := (not_and.mp w) t
      omega
    rw [ite_eq_right t]
    omega
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  change #(M.filter (lost a c)) + (∑ i ∈ M, credit c q i) + #(M.filter g) ≤
    (∑ i ∈ M, credit a p i) + #(M.filter u) + #(M.filter d) + #(M.filter f) at h
  have k : #(M.filter u) + #(M.image (hot c)) ≤ #(M.image (hot a)) := split_count M v.join
  have l : #(M.filter d) + #(M.image (cold a)) ≤ #(M.image (cold c)) := split_count M v.refine_
  have r := card_image_le (s:=M) (f:=cold c)
  unfold amount
  omega

theorem Step.withdraw (v : Step a c) (u₀ : ∀ i, credit c q i ≤ credit a p i)
    (u₁ : ∀ i, g i → f i) (b : Honored M a c p q f g) :
    #(M.filter (begins a c)) + supply M c q g ≤ supply M a p f := by
  have z : ∑ i ∈ M, ((if begins a c i then 1 else 0:ℕ) + (if ¬Falling c i then 1 else 0)) =
      ∑ i ∈ M, ((if lost a c i then 1 else 0) + (if ¬Falling a i then 1 else 0)) := by
    apply sum_congr rfl
    intro i _
    by_cases x : Falling a i <;> by_cases y : Falling c i <;> simp [begins,lost,x,y]
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at z
  change #(M.filter (begins a c)) + #(M.filter fun i => ¬Falling c i) =
    #(M.filter (lost a c)) + #(M.filter fun i => ¬Falling a i) at z
  have e := v.drop u₀ u₁ b
  unfold supply budget
  omega

end NR53.Activity
