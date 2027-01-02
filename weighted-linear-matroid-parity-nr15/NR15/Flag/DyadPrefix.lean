import NR15.Flag.DyadLine

/-! The sum of scheduled increments has exactly the same value as the
sum of ordinary increments at every exceptional read, including the
very end of the run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h q : ℕ} {P : ℕ → Prop}
    {e : Bool} {ι : Type*} {T : ι → ℝ}
open scoped Classical
variable {A : Type*} [AddCommMonoid A]

def part (P : ℕ → Prop) (n : ℕ) (e : Bool) (w a : ℕ) (g : ℕ → A) :=
  if fires n e w a then
    if Chosen P w (job n e w a) then ∑ j ∈ range w, g (w*job n e w a+j) else 0
  else 0

theorem at_time (f : ∀ t, P t → t < n) (u : q ≤ n)
    (p : Safe P n e q) (g : ℕ → A) (t : ℕ) :
    (∑ l ∈ range (logFactor n+1), term P n e (2^l) q g t) =
      if P t ∧ visit n e t < q then g t else 0 := by
  by_cases h : P t
  · obtain ⟨l,a,b⟩ := exists_level h f
    rw [sum_eq_single_of_mem l (mem_range.mpr (Nat.lt_succ_of_le a))]
    · have v : 0 < 2^l := by positivity
      have d := seen v f u p b (here v)
      rw [term]
      exact if_congr (show (_ ∧ _) ↔ (_ ∧ _) from
        ⟨fun y => ⟨h,d.mp y.1⟩,fun y => ⟨d.mpr y.2,b⟩⟩) rfl rfl
    intro k _ d
    rw [term,ite_eq_right (fun y => d (unique_level y.2 b))]
  rw [ite_eq_right (fun y => h y.1)]
  apply sum_eq_zero
  intro l _
  rw [term,ite_eq_right (fun y => h (y.2.1 _ (here (by positivity))))]

theorem complete_prefix (f : ∀ t, P t → t < n) (u : q ≤ n)
    (p : Safe P n e q) (g : ℕ → A) :
    (∑ a ∈ range q, ∑ l ∈ range (logFactor n+1), part P n e (2^l) a g) =
      ∑ t ∈ range n, if P t ∧ visit n e t < q then g t else 0 := by
  have h (l : ℕ) : ∑ a ∈ range q, part P n e (2^l) a g =
      ∑ t ∈ range n, term P n e (2^l) q g t := by
    have d : 0 < 2^l := by positivity
    exact (jobs (e:=e) d u (fun k => if Chosen P (2^l) k then
      ∑ j ∈ range (2^l), g (2^l*k+j) else 0)).trans (entire d f g)
  rw [sum_comm,sum_congr rfl (fun l _ => h l),sum_comm]
  exact sum_congr rfl (fun t _ => at_time f u p g t)

end NR15.Flag.Dyad
