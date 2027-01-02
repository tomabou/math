import NR15.Flag.JournalExecute

/-! Deferred cost as an integer-valued potential. No forecast is
stored. We minimize over certificates available on the present chain.
Any interval may always be treated as singleton stages. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}


abbrev Rule := ℕ → ℕ → (ℕ → ℕ) → Prop

def use (o n : ℕ) (q : ℕ → ℕ) := ∑ j ∈ range n, q (o+j)

def Good (X : Rule) (o n : ℕ) (q : ℕ → ℕ) :=
  ∀ i j, o ≤ i → i+j ≤ o+n → X i j q

variable {X Y Z : Rule} {q : ℕ → ℕ}

theorem concatenated (o n m : ℕ) (q : ℕ → ℕ) :
    use o (n+m) q = use o n q + use (o+n) m q := by
  unfold use
  rw [sum_range_add]
  simp only [add_assoc]

theorem Good.part (a : Good X o n q) (u : o ≤ p) (v : p+m ≤ o+n) :
    Good X p m q :=
  fun i j b c => a i j (u.trans b) (c.trans v)

/-- A is the price of one intersection of a creation block and a
retirement block. B is the price of one side visit. -/
inductive Bound (X : Rule) (A B : ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil (o : ℕ) : Bound X A B o 0 0
  | single (o : ℕ) : Bound X A B o 1 A
  | run {o n : ℕ} {q : ℕ → ℕ} : Good X o n q → Bound X A B o n (A + B * use o n q)
  | app {o l m j k : ℕ} : Bound X A B o l j → Bound X A B (o+l) m k →
      Bound X A B o (l+m) (j+k)

theorem all (X : Rule) (A B o n : ℕ) : Bound X A B o n (n*A) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ n h => rw [Nat.succ_mul]; exact .app h (.single _)

theorem available (X : Rule) (A B o n : ℕ) : ∃ k, Bound X A B o n k :=
  ⟨_,all ..⟩

def value (X : Rule) (A B o n : ℕ) := Nat.find (available X A B o n)

theorem optimal (X : Rule) (A B o n : ℕ) : Bound X A B o n (value X A B o n) :=
  Nat.find_spec (available X A B o n)

theorem Bound.ge (h : Bound X A B o n k) : value X A B o n ≤ k :=
  Nat.find_min' (available X A B o n) h

theorem ceiling (X : Rule) (A B o n : ℕ) : value X A B o n ≤ n*A := (all ..).ge

@[simp] theorem empty (X : Rule) (A B o : ℕ) : value X A B o 0 = 0 :=
  Nat.eq_zero_of_le_zero (.trans (ceiling ..) (Nat.zero_mul A).le)

theorem combine (X : Rule) (A B o n m : ℕ) :
    value X A B o (n+m) ≤ value X A B o n + value X A B (o+n) m :=
  (Bound.app (optimal ..) (optimal ..)).ge

end NR15.Flag.Debt

