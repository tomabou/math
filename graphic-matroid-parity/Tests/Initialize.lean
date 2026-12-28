import GMP.Execution.Append
import GMP.Execution.Physical
import Mathlib.Algebra.Field.ZMod

/-!
# Traces of dense initialization by a counted loop

The rows are selected at run time and each one has two scalar fields.
The last test reads a row after extending the working tuple. It checks
the exact trace for both an absent and a present row.
-/

namespace GMP.Execution.Initialize

abbrev K := ZMod 2
abbrev Row := ℕ × Bool
abbrev Data := ℕ × Row

def copies : Code K Data (Array Row) :=
  .alloc (.pair .index .bit) (.fst .arg) (.snd .arg)

def first : Code K Data Row :=
  .pipe (.extend (.pair .index .bit) (.fst .arg) (.snd .arg))
    (.observe (.read (.pair .index .bit) (.snd .arg) (.lit .index 0)
      (.lit (.pair .index .bit) (0,false))))

private def start : List Event := [.assign,.arithmetic,.store,.assign]
private def row : List Event :=
  [.guard,.load,.store,.store,.arithmetic,.store,.arithmetic]
private def test : List Event := [.load,.assign,.compare,.guard]

example : copies.noFill = false := rfl
example : first.noFill = false := rfl
example : copies.explicit.noFill = true := rfl
example : first.explicit.noFill = true := rfl

example (v : Row) : copies.explicit.Executes (0,v) (#[],start ++ [.guard]) :=
  (Code.executes_iff ..).mpr rfl

example (v : Row) : copies.explicit.Executes (2,v)
    (#[v,v],start ++ row ++ row ++ [.guard]) :=
  (Code.executes_iff ..).mpr rfl

example (v : Row) : first.explicit.Executes (0,v)
    ((0,false),start ++ [.guard,.assign] ++ test) :=
  (Code.executes_iff ..).mpr rfl

example (v : Row) : first.explicit.Executes (2,v)
    (v,start ++ row ++ row ++ [.guard,.assign] ++ test ++ [.load,.load]) :=
  (Code.executes_iff ..).mpr rfl

#guard erase (copies.eval (0,7,true)) == (#[],1)
#guard erase (copies.explicit.eval (0,7,true)) == (#[],5)
#guard erase (copies.eval (2,7,true)) == (#[(7,true),(7,true)],9)
#guard erase (copies.explicit.eval (2,7,true)) == (#[(7,true),(7,true)],19)

/-- The factor attained on an empty fill cannot be lowered for this pass. -/
example (v : Row) :
    (copies.explicit.eval (0,v)).2.length = 5 * (copies.eval (0,v)).2.length := rfl

#print axioms GMP.Execution.Code.explicit_spec
#print axioms GMP.Execution.Code.explicit_noFill

end GMP.Execution.Initialize
