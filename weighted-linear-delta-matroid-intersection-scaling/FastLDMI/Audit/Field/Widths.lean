import FastLDMI.MM.Run

/-!
A frame supplies its three stored lengths and its parent. The constant
one is available at the terminal frame. Heights and power expressions
are absent from the data read from a nonterminal frame.
-/
namespace FastLDMI.Audit.FieldCheck
open MM

variable {a b c r h : Nat}

def has : {h : Nat} → Stack a b c h → Nat → Prop
  | _,.tip,n => n = 1
  | _,.node p q r s,n => n = p.length ∨ n = q.length ∨ n = r.length ∨ has s n

theorem rows (s : Stack a b c h) : has s (a^h) := by
  cases s with
  | tip => rfl
  | node p q r t => exact Or.inl p.correct.symm

theorem cols (s : Stack a b c h) : has s (b^h) := by
  cases s with
  | tip => rfl
  | node p q r t => exact Or.inr (Or.inl q.correct.symm)

theorem mid (s : Stack a b c h) : has s (c^h) := by
  cases s with
  | tip => rfl
  | node p q r t => exact Or.inr (Or.inr (Or.inl r.correct.symm))

theorem older (s : Stack a b c (h+1)) {d : Nat} (e : has s.parent d) : has s d := by
  cases s with
  | node p q r t => exact Or.inr (Or.inr (Or.inr e))

/-- All scalable inputs are headers. A seed supplies a fixed finite
alphabet of factors, ranks and coefficient pack lengths. -/
def alphabet (a b c r i : Nat) := i = a ∨ i = b ∨ i = c ∨ i = r

def heads (m n k : Nat) (s : Stack a b c h) (r i : Nat) :=
  i = m ∨ i = n ∨ i = k ∨ alphabet a b c r i ∨ has s i

end FastLDMI.Audit.FieldCheck
