import GMP.Execution.Code
import Mathlib.Algebra.Field.ZMod

/-!
# Moving the three indices of a sparse descriptor

Each row holds a label and a sparse table. Its four fields travel
together. A failed exchange returns the supplied replacement.
-/

namespace GMP.Execution.HeaderExample

open GMP.Cost ScalarTrace

abbrev K := ZMod 2
abbrev Row := ℕ × Sparse
abbrev Desk := Array Row × Row
abbrev Snapshot := ℕ × ℕ × ℕ

def layout : Format K true Row := .pair .index .sparse

example : layout.width = 4 := rfl

example (x : Row) : (Code.append layout).eval (#[],x) =
    (#[x],[.load,.store,.store,.store,.store,.arithmetic,.store]) := rfl

example (x y : Row) : (Code.exchange layout).eval (0,#[x],y) =
    ((#[y],x),[.load,.compare,.guard,.load,.load,.load,.load,
      .store,.store,.store,.store]) := rfl

example (x y : Row) : (Code.exchange layout).eval (1,#[x],y) =
    ((#[x],y),[.load,.compare,.guard]) := rfl

def write (i v : ℕ) : Code K Sparse Sparse :=
  .input (.save (.pair .index .index) (.lit (.pair .index .index) (i,v))) .sparseWrite

def make (tag v : ℕ) : Code K Unit Row :=
  .input (.take .index (.lit .index 4)) <|
  .output (.pipe .reserve (write 1 v)) (.comp (.save .index (.lit .index tag)) .swap)

def exchangeAt (i : ℕ) : Code K Desk Desk :=
  .input (.comp (.save .index (.lit .index i)) .swap) (.exchange layout)

def read (i : ℕ) : ScalarTerm K Desk ℕ :=
  .input (.pair (.snd (.snd .arg)) (.lit .index i)) .sparse

/-- The label followed by the values at addresses 1 and 2. -/
def snapshot : ScalarTerm K Desk Snapshot :=
  .bind (read 1) <|
  .bind (.input (.fst .arg) (read 2)) <|
  .value (.pair .index (.pair .index .index))
    (.pair (.fst (.snd (.fst (.fst .arg)))) (.pair (.snd (.fst .arg)) (.snd .arg)))

/-- The desk has just one slot. Write 41 at address 2 of the row
returned by the first exchange, then inspect both owners. -/
def test (i : ℕ) : Code K Unit (Snapshot × Snapshot) :=
  .pipe (.fresh layout) <|
  .invoke .unit (.lit .unit ()) (make 5 7) <|
  .pipe (.append layout) <|
  .invoke .unit (.lit .unit ()) (make 6 9) <|
  .pipe (exchangeAt i) <|
  .pipe (.frame (.frame (write 2 41))) <|
  .bind snapshot <|
  .input .swap <|
  .frame (.pipe (exchangeAt 0) (.observe snapshot))

-- The miss skips precisely the four loads and four stores of one exchange.
#guard erase ((test 0).eval ()) == (((5,7,41),(6,9,0)),262)
#guard erase ((test 1).eval ()) == (((6,9,41),(5,7,0)),254)

end GMP.Execution.HeaderExample
