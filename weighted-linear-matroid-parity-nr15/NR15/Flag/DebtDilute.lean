import NR15.Flag.DebtSplit

/-! When an interval is divided for adaptive contacts the two new sets of
probes split the old probe budget. Hence no additional interval fee is
needed, even if the cut goes through a single retirement certificate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}

theorem Bound.dilute (h : Bound X A B o n k) (b : C ≤ A) :
    value X C B o n ≤ k := by
  induction h with
  | nil o => simp
  | single o => exact (Bound.single (X:=X) (A:=C) (B:=B) o).ge.trans b
  | @run o n q g => exact (Bound.run (A:=C) (B:=B) g).ge.trans (Nat.add_le_add_right b _)
  | app _ _ ih₁ ih₂ => exact (combine ..).trans (Nat.add_le_add ih₁ ih₂)

theorem Bound.apportioned (h : Bound X A B o n k) (b : C+D ≤ A)
    (m : ℕ) (u : m ≤ n) :
    value X C B o m + value X D B (o+m) (n-m) ≤ k := by
  induction h generalizing m with
  | nil o => simp [show m = 0 by omega]
  | single o =>
    have e : m = 0 ∨ m = 1 := by omega
    rcases e with rfl|rfl
    · simpa using (Bound.single (X:=X) (A:=D) (B:=B) o).ge.trans (show D ≤ A by omega)
    simpa using (Bound.single (X:=X) (A:=C) (B:=B) o).ge.trans (show C ≤ A by omega)
  | @run o n q g =>
    have u₀ := (Bound.run (A:=C) (B:=B) (g.part (p:=o) (m:=m) le_rfl (by omega))).ge
    have u₁ := (Bound.run (A:=D) (B:=B) (g.part (p:=o+m) (m:=n-m) (by omega) (by omega))).ge
    have e := concatenated o m (n-m) q
    rw [Nat.add_sub_of_le u] at e
    rw [e,mul_add]
    omega
  | @app o a b' i j h₁ h₂ ih₁ ih₂ =>
    by_cases t : m ≤ a
    · have w := combine X D B (o+m) (a-m) b'
      rw [show o+m+(a-m) = o+a by omega,show a-m+b' = a+b'-m by omega] at w
      have := ih₁ m t
      have := h₂.dilute (show D ≤ A by omega)
      omega
    have w := combine X C B o a (m-a)
    rw [show a+(m-a) = m by omega] at w
    have u' := ih₂ (m-a) (by omega)
    rw [show o+a+(m-a) = o+m by omega,show b'-(m-a) = a+b'-m by omega] at u'
    have := h₁.dilute (show C ≤ A by omega)
    omega

theorem apportion (X : Rule) (b : C+D ≤ A) (B o n m : ℕ) :
    value X C B o n + value X D B (o+n) m ≤ value X A B o (n+m) := by
  simpa using (optimal X A B o (n+m)).apportioned b n (Nat.le_add_right _ _)

theorem first_le (X : Rule) (b : C ≤ A) (B o n m : ℕ) :
    value X C B o n ≤ value X A B o (n+m) :=
  (Nat.le_add_right _ _).trans (apportion X (show C+0 ≤ A by omega) B o n m)

theorem last_le (X : Rule) (b : C ≤ A) (B o n m : ℕ) :
    value X C B (o+n) m ≤ value X A B o (n+m) :=
  (Nat.le_add_left _ _).trans (apportion X (show 0+C ≤ A by omega) B o n m)

end NR15.Flag.Debt

