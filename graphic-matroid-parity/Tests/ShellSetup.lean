import GMP.Shell.Lookup

namespace GMP.Shell.Examples

-- A two-step shell with its second step central. The scan order uses raw names.
def a : Array Position := #[Position.blank,(2,7,true,true,false,1),(4,7,true,false,false,0),
  (3,7,false,true,false,2),(3,7,false,false,false,0),(0,0,true,true,true,0),
  Position.blank,(4,7,true,false,false,0),Position.blank,Position.blank]

def b := (setup a #[3,1] 2 5 3).1

#guard b.1.1.size == 24
#guard (Meta.readAt b.1.1 2).zeroId == 20
#guard (Meta.readAt b.1.1 6).zeroId == 22
#guard (Meta.readAt b.1.1 7).zeroId == 22
#guard (Meta.readAt b.1.1 10).kind == 2
#guard b.1.2.2 == #[(6,7),(22,23)]
#guard Groups.slice b.2.1 20 == [20,2]
#guard Groups.slice b.2.1 22 == [22,6]
#guard Groups.slice b.2.2 7 == [2,6,20,22]
#guard (setup a #[3,1] 2 5 3).2 ≤ 138 + 651*10 + 671*2 + 94*2

end GMP.Shell.Examples
