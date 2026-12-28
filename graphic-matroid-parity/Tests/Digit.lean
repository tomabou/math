import GMP.Queries.Digit.System
import GMP.Tour.Parity
import GMP.Tour.Chords

namespace GMP.Queries.Digit.Dynamic.Tests

def initialArray := (setup 2 (0 : ℕ) ((4,2,1),4)).1
def one := (step 2 (initialArray,true,0,0,1,10)).1
def two := (step 2 (one,true,1,0,3,11)).1
def three := (step 2 (two,true,2,0,3,12)).1
def four := (step 2 (three,true,3,0,3,13)).1

def finalCells (z : store 2 ℕ) : Registry ((ℕ × ℕ) × (ℕ × ℕ)) := z.2.2.2.2

-- Positions 2,1 are adjacent and 3,2 are adjacent. Their second
-- stage join traverses label 12 twice.
#guard (setup 2 (0 : ℕ) ((4,2,1),4)).2 == 1 + 3*4 + 2*(17+17*4+11*8)
#guard one.2.1[0]? == some (true,0,0,1,10)
#guard two.2.1[0]?.map Prod.fst == some false
#guard two.2.2.2.1[1]? == some (true,1,3,1,11,10)
#guard (finalCells four)[3]? == some (true,3,3,3,(13,12),12,11)

-- Deletion reconnects 3 and 1. The earlier closed walk disappears.
def removed := step 2 (four,false,2,0,3,12)
#guard removed.1.2.1[3]? == some (true,3,0,3,13)
#guard removed.1.2.2.2.1[3]? == some (true,3,3,3,13,11)
#guard (finalCells removed.1)[3]?.map Prod.fst == some false
#guard removed.2 ≤ charge 2

-- The old slot now belongs to a different group.
def reused := step 2 (removed.1,true,2,2,0,18)
#guard reused.1.2.1[2]? == some (true,2,2,0,18)
#guard reused.2 ≤ charge 2

#print axioms GMP.Queries.Digit.Dynamic.answer
#print axioms GMP.Queries.Digit.Dynamic.step_spec
#print axioms GMP.Queries.Digit.Dynamic.setup_cost
#print axioms GMP.Tour.Classes.reduction
#print axioms GMP.Tour.Nested.partition

end GMP.Queries.Digit.Dynamic.Tests
