import GMP.Near.Replay.Menu
import GMP.Near.Replay.Schedule
import GMP.Near.Pivots.Search

namespace GMP.Near.Replay.Examples

open GMP.Queries.Digit

def z : Radix.Key := (0,0,0,0)
def x : Radix.Key := (0,1,0,0)

-- A nonsingular two-slot pivot with an exceptional first contact.
def d : Sheet := (1,#[x,z],#[z,z],#[x,z],#[1,0,0,1])
def deck := (prepare d).1

def valueAt (a b : ℕ) (v : Bit) := (individual (deck,(z,a,0),(z,b,0),v)).1
#guard valueAt 1 1 0 == 1
#guard valueAt 1 2 0 == 0
#guard valueAt 1 1 1 == 0
#guard valueAt 2 2 0 == 1

def yes (rho : ℕ) (b : Bool) :=
  let c := (issue (deck,((z,1,0),blank),rho,0)).1
  (probe (deck,Aggregate.copy c b,x)).1

#guard yes 0 false
#guard !yes 0 true
#guard !yes 1 false
#guard yes 1 true

def marks : Pivots.Line := #[((3,1,true),x),((4,2,true),x),((3,1,false),z),((0,0,false),z)]
def book := (Pivots.store marks).1
#guard (Pivots.locate (book,3,3,false)).1 == 3
#guard (Pivots.locate (book,3,3,true)).1 == 1
#guard (Pivots.locate (book,3,0,false)).1 == 0
#guard (Pivots.locate (book,3,4,false)).1 == 0

#print axioms GMP.Panels.FrozenChart.Itinerary.Travels.evaluate
#print axioms GMP.Near.Replay.prepare_spec
#print axioms GMP.Near.Replay.individual_spec
#print axioms GMP.Near.Replay.Sent.score
#print axioms GMP.Near.Replay.tests
#print axioms GMP.Near.Pivots.search_spec

end GMP.Near.Replay.Examples
