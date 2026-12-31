import NR53.ActivityChange

/-! A linear budget for each marked side, independent of the number of moves, the initial branch depths and the number of opposite axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Activity
open Finset Classical Skew.Hubs Stages
variable {I : Type} [Fintype I] [DecidableEq I] {M : Finset I}
  {a b c : Stage I} {i j : I} {f g : I → I} {p q : I → ℤ}

def begins (a c : Stage I) (i : I) := ¬Falling a i ∧ Falling c i

def amount (M : Finset I) (a : Stage I) (p : I → ℤ) :=
  (∑ i ∈ M, credit a p i) + #(M.image (hot a)) + (#M - #(M.image (cold a)))

def budget (M : Finset I) (a : Stage I) (p : I → ℤ) :=
  amount M a p + #(M.filter fun i => ¬Falling a i)

theorem amount_le (M : Finset I) (a : Stage I) (p : I → ℤ) : amount M a p ≤ 17 * #M := by
  have q : ∑ i ∈ M, credit a p i ≤ ∑ _i ∈ M, 15 := by
    apply sum_le_sum
    intro i _
    exact credit_le a p i
  rw [sum_const,smul_eq_mul] at q
  have r := card_image_le (s:=M) (f:=hot a)
  unfold amount
  omega

theorem initial (M : Finset I) (a : Stage I) (p : I → ℤ) :
    #(M.filter (Falling a)) + budget M a p ≤ 18 * #M := by
  have q := card_filter_add_card_filter_not (s:=M) (Falling a)
  have r := amount_le M a p
  unfold budget
  omega

theorem Step.loss (v : Step a c) (u₀ : ∀ i, credit c q i ≤ credit a p i) (b : Receipts M a c p q) :
    #(M.filter (lost a c)) + amount M c q ≤ amount M a p := by
  let u := splitAt M (hot a) (hot c)
  let d := splitAt M (cold c) (cold a)
  have h : ∑ i ∈ M, ((if lost a c i then 1 else 0) + credit c q i) ≤
      ∑ i ∈ M, (credit a p i + (if u i then 1 else 0) + (if d i then 1 else 0)) := by
    apply sum_le_sum
    intro i e
    have r := u₀ i
    have y : lost a c i → credit c q i = credit a p i → u i ∨ d i := b i e
    by_cases r₀ : credit c q i = credit a p i
    · split_ifs <;> first | omega | tauto
    · split_ifs <;> omega
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  change #(M.filter (lost a c)) + (∑ i ∈ M, credit c q i) ≤
    (∑ i ∈ M, credit a p i) + #(M.filter u) + #(M.filter d) at h
  have k : #(M.filter u) + #(M.image (hot c)) ≤ #(M.image (hot a)) := split_count M v.join
  have l : #(M.filter d) + #(M.image (cold a)) ≤ #(M.image (cold c)) := split_count M v.refine_
  have r := card_image_le (s:=M) (f:=cold c)
  unfold amount
  omega

theorem Step.start (v : Step a c) (u₀ : ∀ i, credit c q i ≤ credit a p i) (b : Receipts M a c p q) :
    #(M.filter (begins a c)) + budget M c q ≤ budget M a p := by
  have z : ∑ i ∈ M, ((if begins a c i then 1 else 0:ℕ) + (if ¬Falling c i then 1 else 0)) =
      ∑ i ∈ M, ((if lost a c i then 1 else 0) + (if ¬Falling a i then 1 else 0)) := by
    apply sum_congr rfl
    intro i _
    by_cases x : Falling a i <;> by_cases y : Falling c i <;> simp [begins,lost,x,y]
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at z
  change #(M.filter (begins a c)) + #(M.filter fun i => ¬Falling c i) =
    #(M.filter (lost a c)) + #(M.filter fun i => ¬Falling a i) at z
  have e := v.loss u₀ b
  unfold budget
  omega

end NR53.Activity
