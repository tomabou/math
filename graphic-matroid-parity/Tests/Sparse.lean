import GMP.Time.Sparse
import Mathlib.Algebra.Field.ZMod

namespace GMP.Cost.Examples

def sample := Sparse.reserve 5
def first := Sparse.setAt (sample.1,2,7)
def second := Sparse.setAt (first.1,4,9)
def third := Sparse.setAt (second.1,2,12)

#guard sample.2 == 6
#guard first.2 == 36 && second.2 == 36 && third.2 == 36
#guard Sparse.probe (third.1,2) == (12,24)
#guard Sparse.probe (third.1,4) == (9,24)
#guard Sparse.probe (third.1,3) == (0,24)
#guard Sparse.probe (third.1,5) == (0,24)
#guard (Sparse.setAt (third.1,5,7)).2 == 2

/-- A hostile initial array. Every position points to the start and
three inverse entries contain recognizable in-range keys. -/
def untouched : Backing := (3,0,#[0,13,2,0,14,1,0,15,0])
def oneWrite := Sparse.update (untouched,0,20)
#guard Sparse.lookup (untouched,2) == (0,24)
#guard Sparse.lookup (oneWrite.1,2) == (0,24)
#guard Sparse.lookup (oneWrite.1,0) == (20,24)

example : Checked (ZMod 2) Sparse.reserve := Sparse.reserve_checked
example : Expr (ZMod 2) Sparse.probe := Sparse.probe_checked
example : Checked (ZMod 2) Sparse.setAt := Sparse.setAt_checked

#print axioms Sparse.reserve_checked
#print axioms Sparse.probe_checked
#print axioms Sparse.setAt_checked

end GMP.Cost.Examples
