import GMP.Queries.Keys.Dynamic
import GMP.Queries.Keys.Walk

namespace GMP.Queries.Keys.Checks

open GMP.Queries.Keys.Index

-- Addresses are deliberately unrelated to the compared coordinates.
def a := build less (10,4)
def b := change less (a.1,true,8,11)
def c := change less (b.1,true,3,5)
def d := change less (c.1,true,7,5)

#guard (query less (a.1,13)).1.2.1 == false
#guard (query less (b.1,13)).1.2 == (true,8)
#guard (query less (c.1,5)).1.2.1 == false
#guard (query less (c.1,6)).1.2 == (true,3)
#guard (query less (d.1,6)).1.2 == (true,7)

def e := change less (d.1,false,3,5)
def f := change less (e.1,false,7,5)
def g := change less (f.1,true,3,0)

#guard (query less (e.1,6)).1.2 == (true,7)
#guard (query less (f.1,6)).1.2.1 == false
#guard (query less (g.1,6)).1.2 == (true,3)
#guard (query less (g.1,6)).1.1 == g.1
#guard (query less (g.1,0)).1.2.1 == false

def odd : Test (ℕ × ℕ) ℕ := (grid 1 0).nz
def h := build odd (2,3)
def k := change odd (h.1,true,1,1,5)
#guard (query odd (k.1,0)).1.2.1 == false
#guard (query odd (k.1,2)).1.2 == (true,1)
#guard (query odd (k.1,6)).1.2.1 == false

#print axioms GMP.Queries.Keys.Index.dynamic
#print axioms GMP.Queries.Keys.grid_walk

end GMP.Queries.Keys.Checks
