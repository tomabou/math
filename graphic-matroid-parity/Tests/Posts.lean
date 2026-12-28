import GMP.Queries.Posts

namespace GMP.Queries.Posts.Examples

open GMP.Panels Classes

def sample : Registry.State Unit :=
  (((#[2,0,1],#[1,2,0]),(#[(true,2,0),(false,1,0),(true,0,0)],#[])),())

#guard Registry.label (sample,0) == ((true,2),6)
#guard Registry.label (sample,1) == ((true,0),6)
#guard Registry.label (sample,3) == ((false,0),6)
#guard Registry.probe (sample,0) == ((true,0,2),4)
#guard Registry.probe (sample,1) == ((false,2,1),4)
#guard Registry.probe (sample,2) == ((true,1,0),4)
#guard Classes.test (1,request 4 4 (true,2)) == ((true,33),22)
#guard Classes.test (0,request 4 4 (true,2)) == ((false,32),22)
#guard Classes.test (3,request 4 4 (true,2)) == ((true,35),22)
#guard Classes.test (2,request 4 4 (true,2)) == ((false,34),22)
#guard Classes.test (3,request 4 4 (false,2)) == ((true,35),22)
#guard Classes.test (5,request 4 4 (true,2)) == ((false,37),26)
#guard Classes.test (6,request 4 4 (true,2)) == ((true,38),26)
#guard Classes.family 2 && !Classes.family 0
#guard Classes.family 7 && !Classes.family 4
#guard (emit (7,(1,0),true,false) 11).1 == (true,7,11,1,0)

#print axioms Holds.eligible
#print axioms Holds.hunt
#print axioms Date.cell
#print axioms Date.supports
#print axioms start_spec
#print axioms Holds.replace_paid
#print axioms ShortTests.rules
#print axioms short_price
#print axioms Transition.moves
#print axioms Transition.short

end GMP.Queries.Posts.Examples
