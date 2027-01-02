import NR15.Flag.DebtJournal

/-! Passing to a subfamily of probes, reversing a replay or
renaming a persistent target does not increase the valuation.
The actual physical correction coefficient may also change. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}

open NR15.Flag.Journal NR15.Flag.Lane
variable {F : Type} [Field F] [DecidableEq F] {x y : Book F} {S : Finset Piece}


def echoes (x y : Book F) (t u i j : ℕ) :=
  (record x t).1.1 = (record y u).1.1 ∧
  (record x t).1.2.2 = (record y u).1.2.2 ∧ key x t i = key y u j

def likeness (x y : Book F) (o p n : ℕ) :=
  ∀ s l, s+l ≤ n → ∀ j, liveSpan y j (p+s) l →
    ∃ i, liveSpan x i (o+s) l ∧ ∀ t < l, echoes x y (o+s+t) (p+s+t) i j

theorem repeat_visible {a b : Meta F} {v w : Marks.Spot}
    (h : a.1 = b.1) (k : a.2.2 = b.2.2) (e : i = j)
    (z : Visible a i v w o) : Visible b j v w o := by
  rcases a with ⟨a,u,y⟩
  rcases b with ⟨b,r,t⟩
  change a = b at h
  change y = t at k
  subst b t j
  exact ⟨z.order,z.price,z.pivot⟩

theorem payment (a : likeness x y o p n) : Map (rule x) (rule y) o p n := by
  intro s l h q r e g j u
  obtain ⟨i,v,t⟩ := a s l h j u
  obtain ⟨z,w⟩ := g i v
  refine ⟨z,fun m b => ?_⟩
  rw [← e _ b]
  obtain ⟨z₁,z₂,z₃⟩ := t _ b
  exact repeat_visible z₁ z₂ z₃ (w _ b)

end NR15.Flag.Debt

