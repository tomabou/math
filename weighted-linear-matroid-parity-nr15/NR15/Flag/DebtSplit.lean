import NR15.Flag.Debt

/-! Splitting the least bill at a previously unknown date costs
at most one new piece. This is also true after a partial removal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}


theorem Bound.split (h : Bound X A B o n k) (m : ℕ) (u : m ≤ n) :
    value X A B o m + value X A B (o+m) (n-m) ≤ k + A := by
  induction h generalizing m with
  | nil o => simp [show m = 0 by omega]
  | single o =>
    have := ceiling X A B o 1
    have e : m = 0 ∨ m = 1 := by omega
    rcases e with rfl|rfl <;> simp at * <;> omega
  | @run o n q g =>
    have u₀ := (Bound.run (A:=A) (B:=B) (g.part (p:=o) (m:=m) le_rfl (by omega))).ge
    have u₁ := (Bound.run (A:=A) (B:=B) (g.part (p:=o+m) (m:=n-m) (by omega) (by omega))).ge
    have e := concatenated o m (n-m) q
    rw [Nat.add_sub_of_le u] at e
    rw [e,mul_add]
    omega
  | @app o a b i j h₁ h₂ ih₁ ih₂ =>
    by_cases t : m ≤ a
    · have w := combine X A B (o+m) (a-m) b
      rw [show o+m+(a-m) = o+a by omega,show a-m+b = a+b-m by omega] at w
      have := ih₁ m t
      have := h₂.ge
      omega
    have w := combine X A B o a (m-a)
    rw [show a+(m-a) = m by omega] at w
    have u' := ih₂ (m-a) (by omega)
    rw [show o+a+(m-a) = o+m by omega,show b-(m-a) = a+b-m by omega] at u'
    have := h₁.ge
    omega

theorem divide (X : Rule) (A B o n m : ℕ) :
    value X A B o n + value X A B (o+n) m ≤ value X A B o (n+m) + A := by
  simpa using (optimal X A B o (n+m)).split n (Nat.le_add_right _ _)

end NR15.Flag.Debt

