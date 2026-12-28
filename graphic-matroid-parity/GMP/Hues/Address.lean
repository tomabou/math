import GMP.Hues.Book
import GMP.Bands.Rules
import GMP.Time.Sparse

/-!
# Direct addressing of private classes

The address is quadratic in the two indices of a class. It does not
depend on the current keep bits or on the color partition. The low
coordinate is one plus the crest, so request zero is never occupied.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Near.Fixed

abbrev Header := ℕ × Bool × ℕ
abbrev Data := Array Shell.Meta

def square (a b : ℕ) := (a+b)*(a+b)+a

theorem square_lt {a b c d : ℕ} (sm : a+b < c+d) :
    square a b < square c d := by
  have f := Nat.mul_le_mul sm sm
  unfold square
  rw [Nat.succ_mul,Nat.mul_succ] at f
  omega

theorem square_eq {a b c d : ℕ} (same : square a b = square c d) :
    a = c ∧ b = d := by
  rcases lt_trichotomy (a+b) (c+d) with h|h|h
  · exact False.elim ((square_lt h).ne same)
  · unfold square at same
    rw [h] at same
    omega
  · exact False.elim ((square_lt h).ne same.symm)

def address (y : Header) := 2*square y.1 y.2.2 + (if y.2.1 then 1 else 0)

theorem injective : Function.Injective address := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ same
  cases b <;> cases e <;> simp [address] at same ⊢
  all_goals try omega
  all_goals exact square_eq (by omega)

def headAt (p : Data × ℕ) : Header :=
  let a := Shell.Meta.readAt p.1 p.2
  (a.level,Contact.late (a.shell,a.step,Plugs.turn a p.2),a.shell+1)

def indexAt (p : Data × ℕ) := address (headAt p)

def addressCode : Formula Bit address := by fixed_formula
def headCode : Formula Bit headAt := by fixed_formula
def indexCode : Formula Bit indexAt := by fixed_formula [headCode,addressCode]

end GMP.Hues.Private
