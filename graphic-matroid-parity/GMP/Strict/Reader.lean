import GMP.Locality.First
import GMP.Bounded.Solver

/-!
# The first scan with no large index literals

Three arithmetic operands change in the scan. Construct the
factor four and the offset two from one. The two calls of Screen.edge
and all the work on the resulting endpoints remain unchanged.
-/

namespace GMP.Execution.Strict

open GMP.Screen GMP.Reduction.ArrayCode Constants

abbrev Source := Array ℕ × ℕ

/-- Four from two additions. -/
def base : T Source ℕ :=
  .bind (.idx .add (number 1) (number 1)) <|
  .bind (.idx .add (.snd .arg) (.snd .arg)) <|
  .idx .mul (.snd .arg) (.snd (.fst (.fst .arg)))

def second : T ((Source × ℕ) × Edge) ℕ :=
  .bind (.idx .add (number 1) (number 1)) <|
  .idx .add (.snd (.fst (.fst .arg))) (.snd .arg)

def reader : T Source Pair :=
  .bind base <|
  .bind (.input (.pair (.fst (.fst .arg)) (.snd .arg)) Screen.edge) <|
  .bind second <|
  .bind (.input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd .arg)) Screen.edge) <|
  .value two (.pair (.snd (.fst (.fst .arg))) (.snd .arg))

def countPairs : T GMP.Input ℕ :=
  .bind (.size (.snd .arg)) <|
  .bind (.idx .add (number 1) (number 1)) <|
  .bind (.idx .add (.snd .arg) (.snd .arg)) <|
  .idx .div (.snd (.fst (.fst .arg))) (.snd .arg)

theorem reader_eq (x : Source) :
    (reader.eval x).1 = (Screen.labels.eval x).1 ∧
    (reader.eval x).2.length = (Screen.labels.eval x).2.length + 6 := ⟨rfl,rfl⟩

theorem pair_count (x : GMP.Input) :
    (countPairs.eval x).1 = (Screen.pairs.eval x).1 ∧
    (countPairs.eval x).2.length = (Screen.pairs.eval x).2.length + 4 := ⟨rfl,rfl⟩

theorem clean : term reader = [] ∧ term countPairs = [] := by
  simp [reader,countPairs,base,second,Screen.edge,number,term,view,fields]

abbrev Argument := ℕ × Screen.State
abbrev Rest := P (Argument × Pair) Screen.State

def request : V Argument Source :=
  .pair (.comp (.fst (.snd .arg)) (.snd (.fst .arg))) (.fst .arg)

def dispatch (t : T Source Pair) (rest : Rest) : P Argument Screen.State :=
  .bind (.idx .add (.fst .arg) (number 1)) <|
  .bind (.idx .sub (.snd (.fst (.snd (.fst .arg)))) (.snd .arg)) <|
  .input (.comp (.split (.comp .fst .snd) .arg) .swap) <|
  .bind (.input request t) rest

/-- Factor out the unchanged suffix of the actual offer. -/
theorem apart : ∃ rest : Rest,
    Screen.step = dispatch Screen.labels rest ∧ literals rest = [] := by
  refine ⟨_,rfl,?_⟩
  with_unfolding_all rfl

/-- The new scan step returns the identical state and costs six
additional events before inserting the domain checks. -/
theorem step_price (rest : Rest) (i : ℕ) (x : Screen.State) :
    ((dispatch reader rest).eval (i,x)).1 =
      ((dispatch Screen.labels rest).eval (i,x)).1 ∧
    ((dispatch reader rest).eval (i,x)).2.length =
      ((dispatch Screen.labels rest).eval (i,x)).2.length + 6 := by
  simp only [dispatch,Code.eval,ScalarTerm.eval,join,List.length_append,List.length_cons,
    (reader_eq _).1,(reader_eq _).2]
  exact ⟨trivial,by omega⟩

end GMP.Execution.Strict
