import GMP.Execution.Scalar

/-! # Event lists for a record with three scalar fields -/

namespace ScalarChecks

open GMP.Execution GMP.Execution.ScalarTrace

abbrev Row := ℕ × Bool × ℕ

def row (b : Bool) : Format Bool b Row := .pair .index (.pair .bit .index)

example (x : Row) : (row false).access .load x = (x,[.load,.load,.load]) := rfl

example (x : Row) :
    (fillCells (row false) x 2).2 =
      [.guard,.store,.store,.store,.arithmetic,
       .guard,.store,.store,.store,.arithmetic,.guard] := rfl

example (x : Row) :
    (ScalarTrace.extend (row true) (#[],x)).2 =
      [.load,.store,.store,.store,.arithmetic,.store] := rfl

example (x y : Row) :
    (ScalarTrace.replace (row true) (0,#[x],y)).2 =
      [.load,.compare,.guard,.load,.load,.load,.store,.store,.store] := rfl

example (x y : Row) :
    ScalarTrace.replace (row true) (1,#[x],y) =
      ((#[x],y),[.load,.compare,.guard]) := rfl

end ScalarChecks
