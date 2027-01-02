import NR15.Flag.DebtCost

/-! Uniform numerical execution with no certificate data in the
argument. -/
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


variable {δ : ℝ}

theorem time_bound
    (s : (probes x).1*r ≤ C*A)
    (t : n * allowance x ≤ C*B)
    (b : A*k + B*(∑ i ∈ range (Journal.depth x), q i) ≤ v) :
    Journal.total δ x n r k q ≤ words δ x r C v := by
  have h := scale (δ:=δ) s t b
  unfold Journal.total Journal.layer dues words
  rw [add_assoc (labour x r * _)]
  gcongr

def price (δ : ℝ) (a : Plan F) (r C v : ℕ) :=
  (∑ q ∈ range (Journal.depth a.2.1), small a q) + words δ a.2.1 r C v

variable {ι : Type*} {a : ι → Plan F}
    {N R D P Q V : ι → ℕ}

theorem pay (pos : 0 < δ)
    (f : ∀ i, Fit (a i).2.1 (N i) (R i))
    (s : ∀ i, (probes (a i).2.1).1*R i ≤ D i*P i)
    (t : ∀ i, N i * allowance (a i).2.1 ≤ D i*Q i)
    (u : ∀ i, owed (a i).2.1 (P i) (Q i) ≤ V i) :
    Paid F a (execute ∘ a) (fun i => price δ (a i) (R i) (D i) (V i)) := by
  choose c q p b using fun i => bills (f i) (P i) (Q i)
  apply (paid_execute (a:=a) pos (N:=N) (R:=R) (C:=c) (M:=q)
    (fun i => Classical.choice (p i))).mono
  intro i
  exact add_le_add le_rfl (time_bound (s i) (t i) ((b i).trans (u i)))

end NR15.Flag.Debt

