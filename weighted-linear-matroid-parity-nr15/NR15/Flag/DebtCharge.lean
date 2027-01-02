import NR15.Flag.DebtMap

/-! Online amortization. Price the addition now and keep the best
certificate on the live chain as debt. Retirement is charged twice,
once to release its debt and once to run the inverse operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}


theorem shift (v : Map Y X p o n) (A B i j : ℕ) :
    value X A B o (n+i) + value X A B (o+n) i + value Y A B (p+n) j ≤
      value Y A B p (n+j) + A + 2*value X A B (o+n) i := by
  have u := v.le A B
  have l := combine X A B o n i
  have r := divide Y A B p n j
  omega

theorem touched (v : Map Y X p o n) (h : Bound X A B (o+n) i k)
    (j : ℕ) :
    value X A B o (n+i) + value X A B (o+n) i + value Y A B (p+n) j ≤
      value Y A B p (n+j) + A + 2*k :=
  (shift v A B i j).trans (by have := h.ge; omega)

theorem visit (u : Good X o n q) (A B : ℕ) :
    value X A B o n ≤ A + B*use o n q := (Bound.run u).ge

theorem side (w : Good X (o+1) n q) (A B : ℕ) :
    value X A B o (1+n+1) ≤ 3*A + B*use (o+1) n q := by
  have h := (Bound.app (Bound.app (Bound.single (X:=X) (A:=A) (B:=B) o)
    (Bound.run w)) (.single _)).ge
  omega

end NR15.Flag.Debt

