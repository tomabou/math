import NR15.Flag.DebtMirror

/-! A bill for the actual replay, with the valuation as the
only quantity reflecting possible future charges. -/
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


open NR15.Flag.Dyad
variable {δ : ℝ}

structure Fit (x : Book F) (n r : ℕ) where
  census : Census x
  shape : Journal.Shape x n r
  period : ∀ i, Period (live x i)
  few : ∃ R : Finset ℕ, R.card ≤ r ∧ ∀ i t, live x i t → i ∈ R

def owed (x : Book F) (A B : ℕ) := value (rule x) A B 0 (Journal.depth x)

theorem bills (f : Fit x n r) (A B : ℕ) :
    ∃ c q, Nonempty (Permit x n r c q) ∧
      A*c + B*(∑ t ∈ range (Journal.depth x), q t) ≤ owed x A B := by
  obtain ⟨S,u,b⟩ := minimize A B x
  exact ⟨S.card,(accounts u).mass,
    ⟨Permit.build (accounts u) f.census f.shape f.period f.few⟩,b⟩

def words (δ : ℝ) (x : Book F) (r C v : ℕ) :=
  1 + (Journal.limit x:ℝ) * ((Journal.depth x:ℝ) +
    (labour x r * Journal.depth x + Journal.factor δ x r *
      (10*(probes x).1*r + 18*C*v:ℝ)))

theorem scale
    (s : (probes x).1*r ≤ C*A)
    (t : n * allowance x ≤ C*B)
    (b : A*k + B*u ≤ v) :
    copy δ x r k * (2*r:ℕ) + Journal.side δ x n r * u ≤
      Journal.factor δ x r * (10*(probes x).1*r + 18*C*v:ℝ) := by
  have l : 18 * ((probes x).1*r) * k + 16 * (n*allowance x) * u ≤ 18*C*v := by
    have a := Nat.mul_le_mul_right k s
    have d := Nat.mul_le_mul_right u t
    have e := Nat.mul_le_mul_left C b
    rw [mul_add,← mul_assoc,← mul_assoc] at e
    rw [Nat.mul_assoc 18, Nat.mul_assoc 16, Nat.mul_assoc 18 C]
    omega
  have w : 18 * ((probes x).1*r:ℝ) * k + 16 * (n*allowance x:ℝ) * u ≤ 18*C*v :=
    by exact_mod_cast l
  have z : 0 ≤ Journal.factor δ x r := by unfold Journal.factor; positivity
  unfold copy Journal.side
  push_cast
  linarith only [mul_le_mul_of_nonneg_left w z]

end NR15.Flag.Debt

