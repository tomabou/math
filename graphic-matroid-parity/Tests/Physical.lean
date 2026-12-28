import GMP.Execution.Materialize
import Mathlib.Algebra.Field.ZMod

/-!
# Regression for the scalar implementations on dirty storage

Start with a plausible stale inverse position and a correct reverse
key. Neither can be trusted because the live count is zero. Later,
the stale position lies inside the live range but has a mismatched
reverse key. The final test covers a second write to a present key.
-/

namespace GMP.Execution.PhysicalExample

open GMP.Cost Table

abbrev K := ZMod 2

private def cells : Array ℕ := #[2,73,1, 0,47,2, 0,13,0]
private def inspect (a : Backing) (i : ℕ) := (readCells K).eval (a,i)
private def changeCell (a : Backing) (i v : ℕ) := (writeCells K).eval (a,i,v)

private def runExample : Bool :=
  let r := (header K).eval (17,3)
  let a : Backing := (r.1.2.2.1,r.1.2.2.2,cells)
  let b := changeCell a 2 19
  let c := changeCell b.1 1 23
  let d := changeCell c.1 1 29
  let e := changeCell d.1 3 99
  r == ((26,17,3,0),(make 3).2) &&
  a.2.2.size == 9 &&
  erase (inspect a 1) == (0,24) && erase (inspect b.1 1) == (0,24) &&
  erase (inspect b.1 2) == (19,24) && erase (inspect c.1 1) == (23,24) &&
  erase (inspect d.1 1) == (29,24) && erase (inspect d.1 2) == (19,24) &&
  erase (inspect d.1 3) == (0,24) &&
  b.1.2.1 == 1 && c.1.2.1 == 2 && d.1.2.1 == 2 &&
  b.2.length == 36 && b.2 == c.2 && c.2 == d.2 &&
  e == (d.1,[.compare,.guard])

#guard runExample
#guard (header K).eval (42,0) == ((42,42,0,0),(make 0).2)
#guard erase (inspect (0,0,#[]) 0) == (0,24)
#guard changeCell (0,0,#[]) 0 7 == ((0,0,#[]),[.compare,.guard])

#print axioms Table.header_eval
#print axioms Table.cellTerm_eval
#print axioms Table.putCells_eval
#print axioms Table.implement

end GMP.Execution.PhysicalExample
