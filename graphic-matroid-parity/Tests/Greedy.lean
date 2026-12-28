import GMP.Greedy

namespace GMP.Greedy.Examples

def mixed : Input := (9,#[6,3,3,2, 0,0,3,7, 8,2,6,8, 2,3,3,6, 5,7,7,5])

-- The two edges at label 2 would close a cycle together, after label 0.
#guard (run mixed).1 == #[true,false,false,false,false]
#guard (run (0,#[])).1.isEmpty
#guard (run (9,#[0,1,2,3, 4,5,6,7, 1,2,5,6, 3,4,0,8])).1 ==
  #[true,true,true,true]
#guard (run (5,#[0,1,0,2, 0,1,0,3, 0,2,0,4])).1 == #[true,false,false]

end GMP.Greedy.Examples
