import NR15.Tier.IcLight
import NR15.Blank.Charge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Light
open NR15.Root.Weave Finset
open scoped Classical
variable {n : ℕ} {χ : Fin n → Bool} {L U : Set (Fin n)}

theorem more_dark (v : L ⊆ U) : dark χ L ≤ dark χ U := by
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ L
  · simp [h,v h]
  split_ifs <;> first | omega | contradiction

theorem two_more_dark (v : L ⊆ U) {j k : Fin n} (e : j ≠ k)
    (x : j ∈ U) (y : k ∈ U) (a : j ∉ L) (d : k ∉ L) (r : χ j = true) (s : χ k = true) :
    dark χ L + 2 ≤ dark χ U := by
  have h : dark χ L + ∑ i : Fin n, ((if i = j then (1:ℤ) else 0) +
        (if i = k then (1:ℤ) else 0)) ≤ dark χ U := by
    unfold dark
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases q : i = j
    · subst i; simp [e,x,a,r]
    by_cases g : i = k
    · subst i; simp [q,y,d,s]
    rw [ite_eq_right q,ite_eq_right g,add_zero,add_zero]
    by_cases h : i ∈ L
    · simp [h,v h]
    split_ifs <;> first | omega | contradiction
  simpa [sum_add_distrib] using h

theorem balanced (N H x : ℕ) (χ : Fin n → Bool) :
    Balanced χ (charged N H x χ ∅) := by
  intro L U b c v p y
  rcases y with y|y
  swap
  · exact (y (Set.disjoint_empty _)).elim
  left
  apply lt_of_lt_of_le y
  unfold score
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · have h := more_dark (χ:=χ) v
    by_cases d : c = true ∧ b = false
    · obtain ⟨j,k,e,l,m,q,r,t,s⟩ := p d.1 d.2
      have a := two_more_dark v e l m q r t s
      rw [d.1,d.2]
      simp only [Bool.false_eq_true,ite_false,ite_true]
      omega
    cases b <;> cases c <;> simp at d ⊢ <;> omega
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ L
  · simp [h,v h]
  simp only [ite_eq_right h]
  split <;> positivity

end NR15.Flag.Lobby
