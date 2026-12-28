import GMP.Queries

namespace GMP.Queries.Schedule.Examples

open GMP.Cost Levels
open Keys (Bit)

-- Non-dyadic horizon, upper and lower sequences, and all five calendar readers.
def x := (make 4 8192 ((9,8,7),19,32,109)).1
def get (z : Packet × ℕ) := ret z

#guard x.2.1 == 5 && x.2.2.1 == 1
#guard (logarithm 1).1 == 0
#guard (logarithm 0).1 == 0
#guard (logarithm 32).1 == 5
#guard (compute .short 2 x).1 == ((4,65536,6048),56,0,56)
#guard (compute .pair 2 x).1 == ((4,65536,4608),8,0,8)
#guard (compute .upper 1 x).1 == ((16,65536,1843200),32,256,8)
#guard (compute .lower 1 x).1 == ((2,65536,73728),4,0,8)
#guard (compute .lower 6 x).1.1.1 == 8
#guard (compute .upper 5 x).1.1.1 == 32
#guard (whenAt get .pair 2 (x,13)).1.2 == 12
#guard (whenAt get .upper 1 (x,17)).1.2 == 0
#guard (whenAt get .lower 1 (x,17)).1.2 == 16
#guard (size get .upper 1 (x,16)).1.2.2 == (109,32,256)
#guard (header get .pair 2 (x,8)).1.2.2.1 == 4608
#guard (past get .upper 2 (x,8)).1.2 == (9,256)
#guard (now get .short 2 (x,8)).1.2 == (9,56)
#guard (boundary get .lower 2 (x,7)).1.2
#guard !(boundary get .lower 2 (x,8)).1.2

#print axioms logarithm_checked
#print axioms make_checked
#print axioms compute_spec
#print axioms parameters
#print axioms build_one
#print axioms build_two

end GMP.Queries.Schedule.Examples
