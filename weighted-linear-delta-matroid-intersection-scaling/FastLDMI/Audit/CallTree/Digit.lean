import FastLDMI.Audit.CallTree.Epoch

/-! # Complete numerical digit including the initial alignment and exit test -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


variable (E)

def checks (x : Node t m X) : Log E :=
  instructions E [.load] ++ operations E (count E x) ++
    instructions E [.store,.load,.compare,.branch]

theorem checks_eq (x : Node t m X) : tally (checks E x) = E.checks x := by
  simp only [checks,Engine.checks,tally_append,tally_instructions,tally_operations,count_eq]
  apply clock_eq <;> simp [Clock.value,Clock.fields]
  omega

inductive Rounds : Arrows E where
  | done (x) (empty : (count E x).value = 0) :
      Rounds x x (checks E x)
  | more {x v y a c} (live : 0 < (count E x).value)
      (run : Epoch E x v a) (tail : Rounds v y c) :
      Rounds x y (checks E x ++ a ++ c)

inductive Digit : Arrows E where
  | go {x v y a c} (align : Align E x v a) (rounds : Rounds E v y c) :
      Digit x y (a ++ c)

variable {E}

theorem Rounds.exists (h : E.Rounds x y a) : ∃ l, Rounds E x y l ∧ tally l = a := by
  induction h with
  | done x empty =>
    rw [←count_out] at empty
    exact ⟨_,.done x empty,checks_eq _ _⟩
  | more live p _ ih =>
    rw [←count_out] at live
    obtain ⟨_,b,rfl⟩ := Epoch.exists p
    obtain ⟨_,c,rfl⟩ := ih
    exact ⟨_,.more live b c,by rw [tally_append,tally_append,checks_eq]⟩

theorem Rounds.erase (h : Rounds E x y i) : E.Rounds x y (tally i) := by
  induction h with
  | done x empty =>
    rw [count_out] at empty
    rw [checks_eq]
    exact .done x empty
  | more live p _ ih =>
    rw [count_out] at live
    rw [tally_append,tally_append,checks_eq]
    exact .more live p.erase ih

theorem Rounds.unique (det : Deterministic E.op) (h : Rounds E x y i)
    (g : Rounds E x v j) : y = v ∧ i = j := by
  induction h generalizing v j with
  | done x empty =>
    cases g with
    | done => exact ⟨rfl,rfl⟩
    | more live => exact False.elim (Nat.ne_of_gt live empty)
  | more live p _ ih =>
    cases g with
    | done _ empty => exact False.elim (Nat.ne_of_gt live empty)
    | more _ q r =>
      obtain ⟨rfl,rfl⟩ := p.unique det q
      obtain ⟨rfl,rfl⟩ := ih r
      exact ⟨rfl,rfl⟩

theorem Digit.exists (h : E.Digit x y a) : ∃ l, Digit E x y l ∧ tally l = a := by
  cases h with
  | go p q =>
    obtain ⟨_,b,rfl⟩ := Align.exists p
    obtain ⟨_,c,rfl⟩ := Rounds.exists q
    exact ⟨_,.go b c,tally_append _ _⟩

theorem Digit.erase (h : Digit E x y i) : E.Digit x y (tally i) := by
  cases h with
  | go p q =>
    rw [tally_append]
    exact .go p.erase q.erase

theorem Digit.unique (det : Deterministic E.op) (h : Digit E x y i)
    (g : Digit E x v j) : y = v ∧ i = j := by
  cases h with
  | go p q =>
    cases g with
    | go b c =>
      obtain ⟨rfl,rfl⟩ := p.unique det b
      obtain ⟨rfl,rfl⟩ := q.unique det c
      exact ⟨rfl,rfl⟩

theorem digit_iff : E.Digit x y a ↔ ∃ l, Digit E x y l ∧ tally l = a :=
  ⟨Digit.exists,by rintro ⟨_,h,rfl⟩;exact h.erase⟩

end FastLDMI.CallTree
