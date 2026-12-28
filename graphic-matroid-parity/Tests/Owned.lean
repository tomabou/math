import GMP.Execution.Scalar
import Mathlib.Algebra.Field.ZMod

/-!
# Exchanging an owned array and terminating a loop

Read an owned buffer and its label in exchange for a replacement row.
Set the first entry of the returned buffer to its label. Only the
reference to the buffer moves, regardless of its length.
-/

namespace GMP.Execution.OwnedExample

open ScalarTrace

abbrev K := ZMod 2
abbrev Row := Array ℕ × ℕ

def layout : Format K true Row := .pair (.table (.scalar .index)) .index

def mark : Code K Row Row :=
  .input .swap (.output (.update .index .arg (.lit .index 0) (.fst .arg)) .swap)

def edit : Code K (ℕ × Array Row × Row) (Array Row × Row) :=
  .pipe (.exchange layout) (.frame mark)

example (a b : Array ℕ) (u v : ℕ) :
    edit.eval (0,#[(a,u)],(b,v)) =
      ((#[(b,v)],a.setIfInBounds 0 u,u),
        [.load,.compare,.guard,.load,.load,.store,.store,.assign,.store]) := rfl

example (a b : Array ℕ) (u v : ℕ) :
    edit.eval (1,#[(a,u)],(b,v)) =
      ((#[(a,u)],b.setIfInBounds 0 v,v),[.load,.compare,.guard,.assign,.store]) := rfl

#guard edit.eval (0,#[(#[1,2,3],7)],(#[9,8],4)) ==
  ((#[(#[9,8],4)],#[7,2,3],7),
    [.load,.compare,.guard,.load,.load,.store,.store,.assign,.store])

/-- Increment the counter until it reaches three or the fuel runs out. -/
def count : Code K (ℕ × ℕ) (ℕ × ℕ) :=
  .untilFlag (.fst .arg)
    (.bind (.idx .add (.snd (.snd .arg)) (.lit .index 1))
      (.input (.split (.comp .snd .fst) .arg)
        (.bind (.idx .eq (.snd .arg) (.lit .index 3)) (.value .arg))))

#guard count.eval (9,1) ==
  ((9,3),[.guard,.arithmetic,.assign,.compare,.assign,.guard,.arithmetic,
           .guard,.arithmetic,.assign,.compare,.assign,.guard])
#guard erase (count.eval (2,1)) == ((2,3),13)
#guard erase (count.eval (2,0)) == ((2,2),15)
#guard erase (count.eval (0,0)) == ((0,0),1)

end GMP.Execution.OwnedExample
