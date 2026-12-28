import GMP.Execution.Erase
import Mathlib.Algebra.Field.ZMod

/-! Exercise the primitive interpreter directly on small examples. -/

namespace GMP.Execution.Examples

open GMP.Cost

abbrev K := ZMod 2

def powers : Procedure K ℕ (Array ℕ) :=
  .alloc .index .arg (.lit .index 2)

#guard powers.eval 0 == (#[],[.guard])
#guard powers.eval 2 == (#[2,2],
  [.guard,.store,.arithmetic,.guard,.store,.arithmetic,.guard])
#guard powers.measured 10 == (Array.replicate 10 2,31)

def test : Term K (Array Bool × ℕ) Bool :=
  .read .bit (.fst .arg) (.snd .arg) (.lit .bit false)

def skip : Term K (Array Bool × ℕ) Bool :=
  .branch test (.value .bit (.lit .bit true)) (.neg (.lit .bit true))

#guard skip.eval (#[false,true],1) == (true,[.load,.guard])
#guard skip.eval (#[false,true],0) == (false,[.load,.guard,.logic])
#guard skip.eval (#[false,true],2) == (false,[.load,.guard,.logic])

def stopNow : Procedure K ℕ ℕ :=
  .untilFlag .arg (.value (.comp .snd (.save .bit (.lit .bit true))))

#guard stopNow.eval 0 == (0,[.guard])
#guard stopNow.eval 17 == (17,[.guard,.guard])
example : Checked K stopNow.measured := stopNow.sound

def blank := Table.make 3
def entry := Table.write (blank.1,2,91)
def outside := Table.write (entry.1,3,1)
def cells : Array ℕ := #[7,1,2,0,14,2,0,19,8]
def physical : Backing := (3,0,cells)

#guard blank.2.length == 6
#guard entry.2.length == 36
#guard outside.2 == [.compare,.guard]
#guard (Table.read (outside.1,2)).1 == 91
#guard (Table.read (outside.1,3)).1 == 0
#guard (Table.get physical.2 2).1 == 0
#guard (Table.edit (physical,2,91)).2 == entry.2
#guard Table.get (Table.edit (physical,2,91)).1.2 2 == Table.read (entry.1,2)
#guard (Table.read (entry.1,2)).2.length == 24

#print axioms checked_iff
#print axioms Table.realizes_read
#print axioms Table.realizes_write

end GMP.Execution.Examples
