import GMP.Queries.Tracks.Issued

namespace GMP.Queries.Tracks.Examples

def badge : Badge := (5,7,(3,1),0,2)
def code : Signal := ((4,0),((1,3),0,0),(1,0),0,0)

#guard coordinates 4 id (0,badge) == ((1,3),0,2)
#guard coordinates 4 id (2,badge) == ((7,8),0,0)
#guard coordinates 4 (fun t => 3-t) (4,badge) == ((0,2),1,3)
#guard coordinates 4 (fun t => 3-t) (6,badge) == ((7,8),0,0)
#guard key 4 id 0 code == code.2
#guard key 4 id 3 code == request (4,0)
#guard twin #[2,10,9] == ((#[2,10,9],#[2,10,9]),29)
#guard which 4 #[3,5] 2 == 13
#guard which 4 #[3,5] 3 == 14
#guard atClass 3 4 == 1
#guard atClass 3 0 == 0

#print axioms laminar
#print axioms moving
#print axioms Ledger.Present.step
#print axioms commit_spec
#print axioms cost_poly
#print axioms issued
#print axioms Date.change
#print axioms build

end GMP.Queries.Tracks.Examples
