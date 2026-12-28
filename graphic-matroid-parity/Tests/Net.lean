import GMP.Queries.Marks.Drain

namespace GMP.Queries.Net.Examples

open GMP.Cost GMP.Queries.Keys

-- A two-vertex graph with two parallel labeled edges. The first
-- query has even sum on their walk, the second has odd sum.
def test : Test (ℕ × ℕ) ℕ := (Choice.walk 1 Keys.smaller).nz
def blank : Network 1 ℕ := (init 1 test (0:ℕ) (((2,2,1),2),2)).1
def x : Network 1 ℕ := (move 1 test (blank,true,0,0,1,0)).1
def y : Network 1 ℕ := (move 1 test (x,true,1,0,1,3)).1
def readTrue : Reader ℕ ℕ := fun s => frame (fun z : ℕ × ℕ => Cost.lt z.1 z.2) (s.1,s.2,s.1)
def answer (a : Network 1 ℕ) (i : ℕ) := locate 1 test (0:ℕ) readTrue ((a,i),i)

#guard (answer blank 2).1.2.1 == false
#guard (answer x 2).1.2.1 == false
#guard (answer y 0).1.2.1 == false
#guard (answer y 2).1.2 == (true,0)
#guard Marks.load 1 y == 3

-- Drain the three actual changes of representative into a separate
-- comparison index. Address 2 is the label 3 at input slot 1.
def recv := (Index.build less (4,2)).1
def a := Marks.drain 1 (0:ℕ) (Index.change less) (y,recv)
#guard Marks.load 1 a.1.1 == 0
#guard (Index.query less (a.1.2,2)).1.2.1 == false
#guard (answer a.1.1 2).1.2 == (true,0)

-- The active representative now changes back to the first edge.
def z := move 1 test (a.1.1,false,1,0,1,3)
def b := Marks.drain 1 (0:ℕ) (Index.change less) (z.1,a.1.2)
#guard Marks.load 1 z.1 == 2
#guard Marks.load 1 b.1.1 == 0
#guard (answer b.1.1 2).1.2.1 == false
#guard (Index.query less (b.1.2,2)).1.2 == (true,0)

#print axioms Valid.locate
#print axioms Marks.drain_spec
#print axioms Marks.projection
#print axioms Marks.load_change

end GMP.Queries.Net.Examples
