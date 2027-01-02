import NR15.Tier.YaSplit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Filtered
open Classical
variable {T : Type*} [Monoid T]
  {u v : ℕ → T} {A B : ℕ → Prop} {R : ℕ → ℕ → Prop} {k l m n : ℕ}



/-- A filtered product factors when out-of-order retained factors commute. -/
theorem partition (u : ℕ → T) (A B : ℕ → Prop)
    (p : ∀ k < m, A k → ¬B k → ∀ l < k, B l → Commute (u k) (u l))
    (e : ∀ k < m, B k → A k) :
    chain u A m = chain u (fun k => A k ∧ ¬B k) m * chain u B m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have f := ih (fun _ h => p _ (Nat.lt_succ_of_lt h)) (fun _ h => e _ (Nat.lt_succ_of_lt h))
    by_cases b : B m
    · have z : ¬(A m ∧ ¬B m) := fun h => h.2 b
      rw [taken (e _ (Nat.lt_succ_self _) b),skipped (A:=fun i => A i ∧ ¬B i) z,taken b,f,mul_assoc]
    by_cases a : A m
    · have h := commute (A:=B) (p m (Nat.lt_succ_self _) a b)
      rw [taken a,taken (A:=fun i => A i ∧ ¬B i) ⟨a,b⟩,skipped b,f,mul_assoc,mul_assoc,h.eq]
    rw [skipped a,skipped (A:=fun i => A i ∧ ¬B i) (fun h => a h.1),skipped b,f]

end NR15.Filtered
